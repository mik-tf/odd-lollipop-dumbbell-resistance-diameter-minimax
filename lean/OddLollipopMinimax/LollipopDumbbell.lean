import Mathlib
import OddLollipopMinimax.Basic

namespace OddLollipopMinimax

noncomputable section

/-- Convexity of `x ↦ 1 / x` at the midpoint, with exact equality characterization. -/
theorem inv_midpoint_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / ((a + b) / 2) ≤ (1 / a + 1 / b) / 2 := by
  have hdiff : (1 / a + 1 / b) / 2 - 1 / ((a + b) / 2) = (a - b) ^ 2 / (2 * a * b * (a + b)) := by
    field_simp
    ring
  have hnn : 0 ≤ (a - b) ^ 2 / (2 * a * b * (a + b)) := by positivity
  linarith

theorem inv_midpoint_eq_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / ((a + b) / 2) = (1 / a + 1 / b) / 2 ↔ a = b := by
  have hdiff : (1 / a + 1 / b) / 2 - 1 / ((a + b) / 2) = (a - b) ^ 2 / (2 * a * b * (a + b)) := by
    field_simp
    ring
  have hden : 2 * a * b * (a + b) ≠ 0 := by positivity
  constructor
  · intro heq
    have hz : (a - b) ^ 2 / (2 * a * b * (a + b)) = 0 := by linarith
    rw [div_eq_zero_iff] at hz
    rcases hz with hsq | hbad
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd hbad hden
  · intro hab
    subst hab
    ring

/-- Joint convexity (Bergstrom/Thomson) of `(x, t) ↦ x² / t` for `t > 0`. -/
theorem sq_div_convex (x₁ x₂ t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (x₁ + x₂) ^ 2 / (t₁ + t₂) ≤ x₁ ^ 2 / t₁ + x₂ ^ 2 / t₂ := by
  have hdiff : x₁ ^ 2 / t₁ + x₂ ^ 2 / t₂ - (x₁ + x₂) ^ 2 / (t₁ + t₂) =
      (x₁ * t₂ - x₂ * t₁) ^ 2 / (t₁ * t₂ * (t₁ + t₂)) := by
    field_simp
    ring
  have hnn : 0 ≤ (x₁ * t₂ - x₂ * t₁) ^ 2 / (t₁ * t₂ * (t₁ + t₂)) := by positivity
  linarith

/-- Sum-of-squares rational identity for Cauchy-Schwarz on positive weights. -/
lemma weighted_cauchy_identity {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → ℝ)
    (hc : ∀ i ∈ s, 0 < c i) :
    let S := ∑ i ∈ s, c i
    let W := ∑ i ∈ s, w i
    let V := ∑ i ∈ s, (w i) ^ 2 / c i
    V * (S * V - W ^ 2) = ∑ i ∈ s, (c i * V - w i * W) ^ 2 / c i := by
  intro S W V
  have hexpand : ∀ i ∈ s, (c i * V - w i * W) ^ 2 / c i =
      c i * V ^ 2 - 2 * W * (w i * V) + W ^ 2 * ((w i) ^ 2 / c i) := by
    intro i hi
    have hci : c i ≠ 0 := ne_of_gt (hc i hi)
    field_simp
    ring
  rw [Finset.sum_congr rfl hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change V * (S * V - W ^ 2) = S * V ^ 2 - 2 * W * (W * V) + W ^ 2 * V
  ring

/-- Arm Cauchy-Schwarz lower bound `(∑ c_i)(∑ 1/c_i) ≥ m²`. -/
theorem arm_cauchy_schwarz (m : ℕ) (hm : 1 ≤ m) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i) :
    (m : ℝ) ^ 2 ≤ (∑ i : Fin m, c i) * (∑ i : Fin m, 1 / c i) := by
  set S : ℝ := ∑ i : Fin m, c i
  set T : ℝ := ∑ i : Fin m, 1 / c i
  have hT : 0 < T := by
    apply Finset.sum_pos
    · intro i _
      exact div_pos one_pos (hc i)
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hid := weighted_cauchy_identity (Finset.univ : Finset (Fin m)) c (fun _ => (1 : ℝ)) (fun i _ => hc i)
  have hW : (∑ _i : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
  have hV : (∑ i : Fin m, (1 : ℝ) ^ 2 / c i) = T := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  dsimp only at hid
  rw [hW, hV] at hid
  have hrhs : 0 ≤ ∑ i : Fin m, (c i * T - 1 * (m : ℝ)) ^ 2 / c i := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hc i))
  have hlhs : 0 ≤ T * (S * T - (m : ℝ) ^ 2) := by linarith
  have hdiff : 0 ≤ S * T - (m : ℝ) ^ 2 := nonneg_of_mul_nonneg_right hlhs hT
  linarith

/-- Equality in arm Cauchy-Schwarz forces uniform arm conductances. -/
theorem arm_cauchy_schwarz_eq (m : ℕ) (hm : 1 ≤ m) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (heq : (∑ i : Fin m, c i) * (∑ i : Fin m, 1 / c i) = (m : ℝ) ^ 2) :
    ∀ i : Fin m, c i = (m : ℝ) / (∑ j : Fin m, 1 / c j) := by
  set S : ℝ := ∑ i : Fin m, c i
  set T : ℝ := ∑ i : Fin m, 1 / c i
  have hT : 0 < T := by
    apply Finset.sum_pos
    · intro i _
      exact div_pos one_pos (hc i)
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hid := weighted_cauchy_identity (Finset.univ : Finset (Fin m)) c (fun _ => (1 : ℝ)) (fun i _ => hc i)
  have hW : (∑ _i : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
  have hV : (∑ i : Fin m, (1 : ℝ) ^ 2 / c i) = T := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  dsimp only at hid
  rw [hW, hV] at hid
  have hsum_zero : ∑ i : Fin m, (c i * T - 1 * (m : ℝ)) ^ 2 / c i = 0 := by
    have hST : T * ((∑ i : Fin m, c i) * T - (m : ℝ) ^ 2) = 0 := by
      change T * (S * T - (m : ℝ) ^ 2) = 0
      rw [heq]
      ring
    linarith [hid, hST]
  have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin m)), (c i * T - 1 * (m : ℝ)) ^ 2 / c i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hc i)))).mp hsum_zero
  intro i
  have hti := hterm_zero i (Finset.mem_univ i)
  rw [div_eq_zero_iff] at hti
  rcases hti with hsq | hbad
  · have hlin : c i * T - 1 * (m : ℝ) = 0 := sq_eq_zero_iff.mp hsq
    have hTne : T ≠ 0 := ne_of_gt hT
    field_simp
    linarith
  · exact absurd hbad (ne_of_gt (hc i))

/-- Odd-cycle block lower bound `B * R_jf ≥ h_odd(m)²` for any reflection-symmetric allocation. -/
theorem odd_cycle_block_lower_bound (m : ℕ) (hm : 1 ≤ m) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (cfar : ℝ) (hcfar : 0 < cfar) :
    (h_odd m) ^ 2 ≤ (2 * (∑ i : Fin m, a i) + cfar) *
      ((∑ i : Fin m, 1 / a i) * ((∑ i : Fin m, 1 / a i) + 1 / cfar) /
        (2 * (∑ i : Fin m, 1 / a i) + 1 / cfar)) := by
  set A := ∑ i : Fin m, 1 / a i
  set B := 2 * (∑ i : Fin m, a i) + cfar
  set R_jf := A * (A + 1 / cfar) / (2 * A + 1 / cfar)
  have hA : 0 < A := Finset.sum_pos (fun i _ => div_pos one_pos (ha i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set z : ℝ := cfar * A
  have hz : 0 < z := mul_pos hcfar hA
  have hcs : (m : ℝ) ^ 2 ≤ (∑ i : Fin m, a i) * A := arm_cauchy_schwarz m hm a ha
  have hsum_a : (m : ℝ) ^ 2 / A ≤ ∑ i : Fin m, a i := (div_le_iff₀ hA).mpr hcs
  have hB : (2 * (m : ℝ) ^ 2 + z) / A ≤ B := by
    have h1 : B = 2 * (∑ i : Fin m, a i) + z / A := by
      dsimp [B, z]
      field_simp [ne_of_gt hA]
    rw [h1]
    have h2 : (2 * (m : ℝ) ^ 2 + z) / A = 2 * ((m : ℝ) ^ 2 / A) + z / A := by ring
    linarith
  have hR : R_jf = A * (1 + z) / (1 + 2 * z) := by
    dsimp [R_jf, z]
    have hAne : A ≠ 0 := ne_of_gt hA
    have hcfne : cfar ≠ 0 := ne_of_gt hcfar
    field_simp
    ring
  have hR_pos : 0 < R_jf := by
    rw [hR]
    positivity
  have hprod : ((2 * (m : ℝ) ^ 2 + z) / A) * R_jf ≤ B * R_jf :=
    mul_le_mul_of_nonneg_right hB (le_of_lt hR_pos)
  have heq_surd : ((2 * (m : ℝ) ^ 2 + z) / A) * R_jf =
      ((2 * (m : ℝ) ^ 2 + z) * (1 + z)) / (1 + 2 * z) := by
    rw [hR]
    have hAne : A ≠ 0 := ne_of_gt hA
    field_simp
  have hineq := odd_cycle_surd_minimax_ineq m hm z hz
  linarith

/-- Odd-cycle block equality characterizes both uniform arm conductances and the surd far edge. -/
theorem odd_cycle_block_eq_iff (m : ℕ) (hm : 1 ≤ m) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (cfar : ℝ) (hcfar : 0 < cfar) :
    ((2 * (∑ i : Fin m, a i) + cfar) *
      ((∑ i : Fin m, 1 / a i) * ((∑ i : Fin m, 1 / a i) + 1 / cfar) /
        (2 * (∑ i : Fin m, 1 / a i) + 1 / cfar)) = (h_odd m) ^ 2) ↔
      ((∀ i : Fin m, a i = (m : ℝ) / (∑ j : Fin m, 1 / a j)) ∧
        cfar = z_odd m / (∑ j : Fin m, 1 / a j)) := by
  set A := ∑ i : Fin m, 1 / a i
  set B := 2 * (∑ i : Fin m, a i) + cfar
  set R_jf := A * (A + 1 / cfar) / (2 * A + 1 / cfar)
  have hA : 0 < A := Finset.sum_pos (fun i _ => div_pos one_pos (ha i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set z : ℝ := cfar * A
  have hz : 0 < z := mul_pos hcfar hA
  have hcs : (m : ℝ) ^ 2 ≤ (∑ i : Fin m, a i) * A := arm_cauchy_schwarz m hm a ha
  have hsum_a : (m : ℝ) ^ 2 / A ≤ ∑ i : Fin m, a i := (div_le_iff₀ hA).mpr hcs
  have hB : (2 * (m : ℝ) ^ 2 + z) / A ≤ B := by
    have h1 : B = 2 * (∑ i : Fin m, a i) + z / A := by
      dsimp [B, z]
      field_simp [ne_of_gt hA]
    rw [h1]
    have h2 : (2 * (m : ℝ) ^ 2 + z) / A = 2 * ((m : ℝ) ^ 2 / A) + z / A := by ring
    linarith
  have hR : R_jf = A * (1 + z) / (1 + 2 * z) := by
    dsimp [R_jf, z]
    have hAne : A ≠ 0 := ne_of_gt hA
    have hcfne : cfar ≠ 0 := ne_of_gt hcfar
    field_simp
    ring
  have hR_pos : 0 < R_jf := by rw [hR]; positivity
  have heq_surd : ((2 * (m : ℝ) ^ 2 + z) / A) * R_jf =
      ((2 * (m : ℝ) ^ 2 + z) * (1 + z)) / (1 + 2 * z) := by
    rw [hR]
    have hAne : A ≠ 0 := ne_of_gt hA
    field_simp
  have hineq := odd_cycle_surd_minimax_ineq m hm z hz
  constructor
  · intro heq
    have hB_eq : B = (2 * (m : ℝ) ^ 2 + z) / A := by
      have h1 : ((2 * (m : ℝ) ^ 2 + z) / A) * R_jf ≤ B * R_jf :=
        mul_le_mul_of_nonneg_right hB (le_of_lt hR_pos)
      have h2 : (h_odd m) ^ 2 ≤ ((2 * (m : ℝ) ^ 2 + z) / A) * R_jf := by linarith
      have h3 : ((2 * (m : ℝ) ^ 2 + z) / A) * R_jf = B * R_jf := by linarith
      exact mul_right_cancel₀ (ne_of_gt hR_pos) h3.symm
    have hsurd_eq : ((2 * (m : ℝ) ^ 2 + z) * (1 + z)) / (1 + 2 * z) = (h_odd m) ^ 2 := by
      have h1 : ((2 * (m : ℝ) ^ 2 + z) / A) * R_jf ≤ B * R_jf :=
        mul_le_mul_of_nonneg_right hB (le_of_lt hR_pos)
      linarith
    have hz_eq : z = z_odd m := (odd_cycle_surd_minimax_eq_iff m hm z hz).mp hsurd_eq
    have hcs_eq : (∑ i : Fin m, a i) * A = (m : ℝ) ^ 2 := by
      have hB' : B = 2 * (∑ i : Fin m, a i) + z / A := by
        dsimp [B, z]
        field_simp [ne_of_gt hA]
      have hsum_eq : ∑ i : Fin m, a i = (m : ℝ) ^ 2 / A := by
        have h2a : 2 * (∑ i : Fin m, a i) + z / A = (2 * (m : ℝ) ^ 2 + z) / A := by
          linarith [hB', hB_eq]
        have h2m : (2 * (m : ℝ) ^ 2 + z) / A = 2 * ((m : ℝ) ^ 2 / A) + z / A := by ring
        linarith
      rw [hsum_eq]
      field_simp [ne_of_gt hA]
    refine ⟨arm_cauchy_schwarz_eq m hm a ha hcs_eq, ?_⟩
    have hAne : A ≠ 0 := ne_of_gt hA
    dsimp [z] at hz_eq
    field_simp
    linarith
  · rintro ⟨ha_eq, hcf_eq⟩
    have hsum_a_eq : ∑ i : Fin m, a i = (m : ℝ) ^ 2 / A := by
      rw [Finset.sum_congr rfl (fun i _ => ha_eq i)]
      simp [Finset.sum_const]
      ring
    have hz_eq : z = z_odd m := by
      dsimp [z]
      rw [hcf_eq]
      field_simp [ne_of_gt hA]
    have hB_eq : B = (2 * (m : ℝ) ^ 2 + z) / A := by
      dsimp [B, z]
      rw [hsum_a_eq]
      field_simp [ne_of_gt hA]
    rw [hB_eq, heq_surd, hz_eq]
    exact (odd_cycle_surd_minimax_eq_iff m hm (z_odd m) (z_odd_pos m hm)).mpr rfl

/-- Even-cycle block lower bound `B * R_ja ≥ m²` without requiring arm symmetry. -/
theorem even_cycle_block_lower_bound (m : ℕ) (hm : 1 ≤ m) (a b : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (m : ℝ) ^ 2 ≤ ((∑ i : Fin m, a i) + (∑ i : Fin m, b i)) *
      (((∑ i : Fin m, 1 / a i) * (∑ i : Fin m, 1 / b i)) /
        ((∑ i : Fin m, 1 / a i) + (∑ i : Fin m, 1 / b i))) := by
  set A₁ := ∑ i : Fin m, 1 / a i
  set A₂ := ∑ i : Fin m, 1 / b i
  set B := (∑ i : Fin m, a i) + (∑ i : Fin m, b i)
  set R_ja := A₁ * A₂ / (A₁ + A₂)
  have hA₁ : 0 < A₁ := Finset.sum_pos (fun i _ => div_pos one_pos (ha i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hA₂ : 0 < A₂ := Finset.sum_pos (fun i _ => div_pos one_pos (hb i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have h1 : (m : ℝ) ^ 2 / A₁ ≤ ∑ i : Fin m, a i :=
    (div_le_iff₀ hA₁).mpr (arm_cauchy_schwarz m hm a ha)
  have h2 : (m : ℝ) ^ 2 / A₂ ≤ ∑ i : Fin m, b i :=
    (div_le_iff₀ hA₂).mpr (arm_cauchy_schwarz m hm b hb)
  have hR_pos : 0 < R_ja := by dsimp [R_ja]; positivity
  have hB : (m : ℝ) ^ 2 / A₁ + (m : ℝ) ^ 2 / A₂ ≤ B := by dsimp [B]; linarith
  have hprod : ((m : ℝ) ^ 2 / A₁ + (m : ℝ) ^ 2 / A₂) * R_ja ≤ B * R_ja :=
    mul_le_mul_of_nonneg_right hB (le_of_lt hR_pos)
  have hid : ((m : ℝ) ^ 2 / A₁ + (m : ℝ) ^ 2 / A₂) * R_ja = (m : ℝ) ^ 2 := by
    dsimp [R_ja]
    have h1ne : A₁ ≠ 0 := ne_of_gt hA₁
    have h2ne : A₂ ≠ 0 := ne_of_gt hA₂
    have h12ne : A₁ + A₂ ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Unified Cauchy-Schwarz coupling across `r` stem/bridge edges and two cycle blocks (`r ≥ 0`). -/
theorem dumbbell_lower_bound (r : ℕ) (s : Fin r → ℝ) (hs : ∀ k, 0 < s k)
    (B₁ B₂ R₁ R₂ h₁ h₂ : ℝ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (_hR₁ : 0 < R₁) (_hR₂ : 0 < R₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hcyc₁ : h₁ ^ 2 ≤ B₁ * R₁) (hcyc₂ : h₂ ^ 2 ≤ B₂ * R₂)
    (hbudget : (∑ k : Fin r, s k) + B₁ + B₂ = 1) :
    ((r : ℝ) + h₁ + h₂) ^ 2 ≤ (∑ k : Fin r, 1 / s k) + R₁ + R₂ := by
  set S_stem : ℝ := ∑ k : Fin r, s k
  set T_stem : ℝ := ∑ k : Fin r, 1 / s k
  set V : ℝ := T_stem + h₁ ^ 2 / B₁ + h₂ ^ 2 / B₂
  have hR₁_ge : h₁ ^ 2 / B₁ ≤ R₁ := (div_le_iff₀ hB₁).mpr (by linarith [hcyc₁, mul_comm B₁ R₁])
  have hR₂_ge : h₂ ^ 2 / B₂ ≤ R₂ := (div_le_iff₀ hB₂).mpr (by linarith [hcyc₂, mul_comm B₂ R₂])
  have hV_pos : 0 < V := by
    have hTnn : 0 ≤ T_stem := Finset.sum_nonneg (fun k _ => le_of_lt (div_pos one_pos (hs k)))
    have hp1 : 0 < h₁ ^ 2 / B₁ := by positivity
    have hp2 : 0 < h₂ ^ 2 / B₂ := by positivity
    dsimp [V]
    linarith
  let W : ℝ := (r : ℝ) + h₁ + h₂
  have hsum_stem :
      ∑ k : Fin r, (s k * V - W) ^ 2 / s k =
        S_stem * V ^ 2 - 2 * (r : ℝ) * W * V + W ^ 2 * T_stem := by
    have hexp : ∀ k ∈ (Finset.univ : Finset (Fin r)),
        (s k * V - W) ^ 2 / s k = s k * V ^ 2 - 2 * W * V + W ^ 2 * (1 / s k) := by
      intro k _
      have hsk : s k ≠ 0 := ne_of_gt (hs k)
      field_simp
      ring
    rw [Finset.sum_congr rfl hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [S_stem, T_stem]
    ring
  have hcyc_1_id :
      (B₁ * V - h₁ * W) ^ 2 / B₁ = B₁ * V ^ 2 - 2 * h₁ * W * V + W ^ 2 * (h₁ ^ 2 / B₁) := by
    have hB1ne : B₁ ≠ 0 := ne_of_gt hB₁
    field_simp
    ring
  have hcyc_2_id :
      (B₂ * V - h₂ * W) ^ 2 / B₂ = B₂ * V ^ 2 - 2 * h₂ * W * V + W ^ 2 * (h₂ ^ 2 / B₂) := by
    have hB2ne : B₂ ≠ 0 := ne_of_gt hB₂
    field_simp
    ring
  have htot_id :
      V * (1 * V - W ^ 2) =
        (∑ k : Fin r, (s k * V - W) ^ 2 / s k) + (B₁ * V - h₁ * W) ^ 2 / B₁ + (B₂ * V - h₂ * W) ^ 2 / B₂ := by
    rw [hsum_stem, hcyc_1_id, hcyc_2_id]
    have hU : S_stem + B₁ + B₂ = 1 := hbudget
    have hVdef : T_stem + h₁ ^ 2 / B₁ + h₂ ^ 2 / B₂ = V := rfl
    calc
      V * (1 * V - W ^ 2) = (S_stem + B₁ + B₂) * V ^ 2 - 2 * W * W * V + W ^ 2 * V := by
        rw [hU]
        ring
      _ = (S_stem + B₁ + B₂) * V ^ 2 - 2 * ((r : ℝ) + h₁ + h₂) * W * V +
            W ^ 2 * (T_stem + h₁ ^ 2 / B₁ + h₂ ^ 2 / B₂) := rfl
      _ = (S_stem * V ^ 2 - 2 * (r : ℝ) * W * V + W ^ 2 * T_stem) +
            (B₁ * V ^ 2 - 2 * h₁ * W * V + W ^ 2 * (h₁ ^ 2 / B₁)) +
            (B₂ * V ^ 2 - 2 * h₂ * W * V + W ^ 2 * (h₂ ^ 2 / B₂)) := by ring
  have hnonneg : 0 ≤ V * (1 * V - W ^ 2) := by
    rw [htot_id]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg (fun k _ => div_nonneg (sq_nonneg _) (le_of_lt (hs k)))
    · exact div_nonneg (sq_nonneg _) (le_of_lt hB₁)
    · exact div_nonneg (sq_nonneg _) (le_of_lt hB₂)
  have hV_ge : W ^ 2 ≤ V := by
    have := nonneg_of_mul_nonneg_right hnonneg hV_pos
    linarith
  linarith

/-- Lollipop specialization: `r ≥ 1` stem edges and one cycle block (`h₁² ≤ B₁ R₁`). -/
theorem lollipop_lower_bound (r : ℕ) (_hr : 1 ≤ r) (s : Fin r → ℝ) (hs : ∀ k, 0 < s k)
    (B₁ R₁ h₁ : ℝ) (hB₁ : 0 < B₁) (_hR₁ : 0 < R₁) (hh₁ : 0 < h₁)
    (hcyc₁ : h₁ ^ 2 ≤ B₁ * R₁) (hbudget : (∑ k : Fin r, s k) + B₁ = 1) :
    ((r : ℝ) + h₁) ^ 2 ≤ (∑ k : Fin r, 1 / s k) + R₁ := by
  set S_stem : ℝ := ∑ k : Fin r, s k
  set T_stem : ℝ := ∑ k : Fin r, 1 / s k
  set V : ℝ := T_stem + h₁ ^ 2 / B₁
  have hR₁_ge : h₁ ^ 2 / B₁ ≤ R₁ := (div_le_iff₀ hB₁).mpr (by linarith [hcyc₁, mul_comm B₁ R₁])
  have hV_pos : 0 < V := by
    have hTnn : 0 ≤ T_stem := Finset.sum_nonneg (fun k _ => le_of_lt (div_pos one_pos (hs k)))
    have hp1 : 0 < h₁ ^ 2 / B₁ := by positivity
    linarith
  let W : ℝ := (r : ℝ) + h₁
  have hsum_stem :
      ∑ k : Fin r, (s k * V - W) ^ 2 / s k =
        S_stem * V ^ 2 - 2 * (r : ℝ) * W * V + W ^ 2 * T_stem := by
    have hexp : ∀ k ∈ (Finset.univ : Finset (Fin r)),
        (s k * V - W) ^ 2 / s k = s k * V ^ 2 - 2 * W * V + W ^ 2 * (1 / s k) := by
      intro k _
      have hsk : s k ≠ 0 := ne_of_gt (hs k)
      field_simp
      ring
    rw [Finset.sum_congr rfl hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [S_stem, T_stem]
    ring
  have hcyc_1_id :
      (B₁ * V - h₁ * W) ^ 2 / B₁ = B₁ * V ^ 2 - 2 * h₁ * W * V + W ^ 2 * (h₁ ^ 2 / B₁) := by
    have hB1ne : B₁ ≠ 0 := ne_of_gt hB₁
    field_simp
    ring
  have htot_id :
      V * (1 * V - W ^ 2) =
        (∑ k : Fin r, (s k * V - W) ^ 2 / s k) + (B₁ * V - h₁ * W) ^ 2 / B₁ := by
    rw [hsum_stem, hcyc_1_id]
    calc
      V * (1 * V - W ^ 2) = (S_stem + B₁) * V ^ 2 - 2 * W * W * V + W ^ 2 * V := by
        rw [hbudget]
        ring
      _ = (S_stem + B₁) * V ^ 2 - 2 * ((r : ℝ) + h₁) * W * V + W ^ 2 * (T_stem + h₁ ^ 2 / B₁) := by
        rfl
      _ = (S_stem * V ^ 2 - 2 * (r : ℝ) * W * V + W ^ 2 * T_stem) +
            (B₁ * V ^ 2 - 2 * h₁ * W * V + W ^ 2 * (h₁ ^ 2 / B₁)) := by ring
  have hnonneg : 0 ≤ V * (1 * V - W ^ 2) := by
    rw [htot_id]
    refine add_nonneg ?_ ?_
    · exact Finset.sum_nonneg (fun k _ => div_nonneg (sq_nonneg _) (le_of_lt (hs k)))
    · exact div_nonneg (sq_nonneg _) (le_of_lt hB₁)
  have hV_ge : W ^ 2 ≤ V := by
    have := nonneg_of_mul_nonneg_right hnonneg hV_pos
    linarith
  linarith

/-- Odd-cycle perimeter `P_odd = S * d² / z` at the optimal allocation, and exact `P_odd / 4` bound. -/
noncomputable def P_odd_opt (m : ℕ) (S : ℝ) : ℝ :=
  S * (d_odd m) ^ 2 / z_odd m

theorem odd_cycle_perimeter_quarter_eq (m : ℕ) (hm : 1 ≤ m) (S : ℝ) :
    P_odd_opt m S / 4 = S * (h_odd m + 1 / (4 * z_odd m)) := by
  have hz : z_odd m ≠ 0 := ne_of_gt (z_odd_pos m hm)
  have hd_eq : d_odd m = 2 * z_odd m + 1 := by rw [z_odd]; ring
  rw [P_odd_opt, h_odd, hd_eq]
  field_simp
  ring

theorem odd_cycle_joint_to_vertex_le (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (S : ℝ) (hS : 0 < S) :
    ((k : ℝ) * d_odd m * S / (m : ℝ)) * (P_odd_opt m S - (k : ℝ) * d_odd m * S / (m : ℝ)) /
      P_odd_opt m S ≤ h_odd m * S := by
  set x := (k : ℝ) * d_odd m * S / (m : ℝ)
  set P := P_odd_opt m S
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hd_pos : 0 < d_odd m := by linarith [d_odd_gt_one m hm]
  have hz_pos : 0 < z_odd m := z_odd_pos m hm
  have hP_pos : 0 < P := by dsimp [P, P_odd_opt]; positivity
  have hP_eq : P = S * (d_odd m) ^ 2 / z_odd m := rfl
  have hx_le_xm : x ≤ d_odd m * S := by
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
    dsimp [x]
    rw [div_le_iff₀ hm_pos]
    have hmul : (k : ℝ) * (d_odd m * S) ≤ (m : ℝ) * (d_odd m * S) :=
      mul_le_mul_of_nonneg_right hkm (by positivity)
    linarith
  have hxm_lt_halfP : d_odd m * S ≤ P / 2 := by
    rw [hP_eq]
    have hd_gt1 : 1 < d_odd m := d_odd_gt_one m hm
    have h2z : 2 * z_odd m = d_odd m - 1 := by rw [z_odd]; ring
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hz_pos]
    have hmul_eq : 2 * (d_odd m * S) * z_odd m = S * d_odd m * (d_odd m - 1) := by
      calc
        2 * (d_odd m * S) * z_odd m = S * d_odd m * (2 * z_odd m) := by ring
        _ = S * d_odd m * (d_odd m - 1) := by rw [h2z]
    have hdiff : S * d_odd m ^ 2 - S * d_odd m * (d_odd m - 1) = S * d_odd m := by ring
    have hsd_pos : 0 < S * d_odd m := mul_pos hS hd_pos
    linarith
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hmono : x * (P - x) / P ≤ (d_odd m * S) * (P - d_odd m * S) / P := by
    rw [div_le_div_iff_of_pos_right hP_pos]
    have h1 : (d_odd m * S) * (P - d_odd m * S) - x * (P - x) =
        (d_odd m * S - x) * (P - d_odd m * S - x) := by ring
    have h2 : 0 ≤ d_odd m * S - x := sub_nonneg.mpr hx_le_xm
    have h3 : 0 ≤ P - d_odd m * S - x := by linarith
    linarith [mul_nonneg h2 h3]
  have hat_m : (d_odd m * S) * (P - d_odd m * S) / P = h_odd m * S := by
    rw [hP_eq, h_odd]
    have hd_ne : d_odd m ≠ 0 := ne_of_gt hd_pos
    have hSne : S ≠ 0 := ne_of_gt hS
    have hzne : z_odd m ≠ 0 := ne_of_gt hz_pos
    have hz_def : 2 * z_odd m = d_odd m - 1 := by rw [z_odd]; ring
    field_simp
    nlinarith [hz_def]
  linarith

theorem odd_cycle_all_pairs_dominated (m : ℕ) (hm : 1 ≤ m) (S R_other : ℝ)
    (hS : S = h_odd m + R_other) (hR : 1 ≤ R_other) (x : ℝ) :
    x * (P_odd_opt m S - x) / P_odd_opt m S ≤ S ^ 2 := by
  set P := P_odd_opt m S
  have hS_pos : 0 < S := by linarith [h_odd_pos m hm]
  have hP_pos : 0 < P := by
    dsimp [P, P_odd_opt]
    have hd_pos : 0 < d_odd m := by linarith [d_odd_gt_one m hm]
    have hz_pos : 0 < z_odd m := z_odd_pos m hm
    positivity
  have hquad : x * (P - x) / P ≤ P / 4 := by
    rw [div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (2 * x - P)]
  have hq := odd_cycle_perimeter_quarter_eq m hm S
  have hinv := inv_four_z_odd_lt_one m hm
  have hle : S * (h_odd m + 1 / (4 * z_odd m)) ≤ S * (h_odd m + R_other) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hS_pos)
    linarith
  have hS2 : S * (h_odd m + R_other) = S ^ 2 := by rw [← hS]; ring
  linarith

theorem dumbbell_all_pairs_cycle_bound (L₁ L₂ r : ℕ) (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (x : ℝ) (_hx0 : 0 ≤ x) :
    (L₁ % 2 = 1 →
      x * (P_odd_opt ((L₁ - 1) / 2) ((r : ℝ) + h_cycle L₁ + h_cycle L₂) - x) /
        P_odd_opt ((L₁ - 1) / 2) ((r : ℝ) + h_cycle L₁ + h_cycle L₂) ≤
          ((r : ℝ) + h_cycle L₁ + h_cycle L₂) ^ 2) ∧
    (L₁ % 2 = 0 →
      x * (4 * ((L₁ / 2 : ℕ) : ℝ) * ((r : ℝ) + h_cycle L₁ + h_cycle L₂) - x) /
        (4 * ((L₁ / 2 : ℕ) : ℝ) * ((r : ℝ) + h_cycle L₁ + h_cycle L₂)) ≤
          ((r : ℝ) + h_cycle L₁ + h_cycle L₂) ^ 2) := by
  set S := (r : ℝ) + h_cycle L₁ + h_cycle L₂
  have h1 : 1 < h_cycle L₁ := h_cycle_gt_one L₁ hL₁
  have h2 : 1 < h_cycle L₂ := h_cycle_gt_one L₂ hL₂
  have hS_pos : 0 < S := by positivity
  constructor
  · intro hodd
    set m := (L₁ - 1) / 2
    have hm : 1 ≤ m := by omega
    have hL1_eq : h_cycle L₁ = h_odd m := by
      rw [h_cycle]
      simp [hodd, m]
    have hS_eq : S = h_odd m + ((r : ℝ) + h_cycle L₂) := by
      dsimp [S]
      rw [hL1_eq]
      ring
    have hR : 1 ≤ (r : ℝ) + h_cycle L₂ := by linarith
    exact odd_cycle_all_pairs_dominated m hm S ((r : ℝ) + h_cycle L₂) hS_eq hR x
  · intro hev
    set m := L₁ / 2
    have hm : 1 ≤ m := by omega
    have hL1_eq : h_cycle L₁ = (m : ℝ) := by
      rw [h_cycle]
      simp [hev, m]
    set P := 4 * (m : ℝ) * S
    have hP_pos : 0 < P := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have hquad : x * (P - x) / P ≤ P / 4 := by
      rw [div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_nonneg (2 * x - P)]
    have hP4 : P / 4 = (m : ℝ) * S := by dsimp [P]; ring
    have hm_le_S : (m : ℝ) ≤ S := by
      dsimp [S]
      rw [hL1_eq]
      linarith
    have hmS_le_S2 : (m : ℝ) * S ≤ S ^ 2 := by nlinarith
    linarith

end

end OddLollipopMinimax
