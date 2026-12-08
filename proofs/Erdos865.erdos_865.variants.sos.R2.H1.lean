import OMAReductions.R_Erdos865_erdos_865_variants_sos_R2
import Mathlib

open Finset Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos865_erdos_865_variants_sos_R2.H1 := by
  intro hcore k hk
  have hA : (4 : ℝ) ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), (4 : ℝ) ^ (k - 2 - r) =
      2 * 4 ^ (k - 2) * (1 / 2 * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r)) := by
    have e : ∀ r ∈ Icc 1 (k - 2), (4 : ℝ) ^ (k - 2 - r) = 4 ^ (k - 2) * (1 / 4) ^ r := fun r hr => by
      rw [pow_sub₀ (4 : ℝ) (by norm_num) (mem_Icc.1 hr).2, one_div_pow, one_div]
    rw [sum_congr rfl e, ← mul_sum]
    ring
  have hc : 0 ≤ 1 / 2 * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) := by positivity
  set c := 1 / 2 * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r)
  have hD : (0 : ℝ) < 2 * 4 ^ (k - 2) := by positivity
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hj0 : (0 : ℝ) < j := (one_div_pos.2 hε).trans hj
  have hj1 : 1 ≤ j := by exact_mod_cast hj0
  obtain ⟨N₀, h⟩ := hcore k hk j hj1
  filter_upwards [eventually_ge_atTop N₀] with N hN
  obtain ⟨h1, h2⟩ := h N hN
  have h1 := (Nat.cast_le (α := ℝ)).2 h1
  have h2 := (Nat.cast_le (α := ℝ)).2 h2
  push_cast [hj1] at h1 h2
  rw [hA] at h1 h2
  have a1 : j * (Erdos865.f N k : ℝ) ≤ (j + 1) * (c * N) := le_of_mul_le_mul_left (by linarith) hD
  have a2 : (j - 1) * (c * N) ≤ j * (Erdos865.f N k : ℝ) := le_of_mul_le_mul_left (by linarith) hD
  have hcN : 0 ≤ c * N := by positivity
  have he : 1 < ε * j := by rwa [div_lt_iff₀ hε, mul_comm] at hj
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg hcN, abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 he.le) hcN]
