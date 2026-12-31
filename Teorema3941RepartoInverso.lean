import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Teorema #3941 de MILO (`repartoInverso`)
Fecha de certificación: 2026-12-31 (Honda, Tolima, Colombia).
-/

namespace Teorema3941RepartoInverso
set_option maxHeartbeats 4000000

structure Eje (P x y : ℤ) : Prop where
  hi : 25 ≤ P
  odd : P % 2 = 1
  norm : x ^ 2 + y ^ 2 = P ^ 2
  prim : IsCoprime x y

structure Nrm (M U V : ℤ) : Prop where
  hi : 25 ≤ M
  four : M % 4 = 1
  eq : U ^ 2 + V ^ 2 = M ^ 2
  ir : IsCoprime V U

private lemma nzU {M U : ℤ} (hm : 25 ≤ M) (hc : IsCoprime M U) : U ≠ 0 := by
  intro h0
  rw [h0] at hc
  obtain ⟨u, v, huv⟩ := hc
  have h1 : M ∣ 1 := ⟨u, by linarith⟩
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h1
  omega

theorem repartoInverso {P M x y R I U V : ℤ} (h : Eje P x y)
    (m : Nrm M U V) (nr : R ^ 2 + I ^ 2 = M ^ 2)
    (e : (I * x + R * y = 2 * U * y ∧ P * I = V * x + 3 * U * y) ∨
         (P * I = 2 * U * y ∧ I * x + R * y = V * x + 3 * U * y)) :
    ∃ i t : ℤ, I = y * i ∧ V = y * t ∧ IsCoprime t U ∧
      P * (x ^ 2 - y ^ 2) * t ^ 2 + 2 * x * (3 * P - 2 * x) * U * t + 12 * (P - x) * U ^ 2 = 0 ∧
      U ∣ P * (x ^ 2 - y ^ 2) ∧ t ∣ 12 * (P - x) := by
  have o := h.odd
  have hi := h.hi
  have hp : P ≠ 0 := by omega
  have ny : IsCoprime y P := by
    obtain ⟨u, v, f⟩ := h.prim
    exact ⟨2 * u * v * x + (v ^ 2 - u ^ 2) * y, u ^ 2 * P,
      by linear_combination (u * x + v * y + 1) * f - u ^ 2 * h.norm⟩
  have hy : y ≠ 0 := nzU hi ny.symm
  have dy : y ∣ I := by
    rcases e with ⟨a, _⟩ | ⟨a, _⟩
    · exact h.prim.symm.dvd_of_dvd_mul_right (show y ∣ I * x from ⟨2 * U - R, by linarith⟩)
    exact ny.dvd_of_dvd_mul_left (show y ∣ P * I from ⟨2 * U, by linarith⟩)
  obtain ⟨i, hI⟩ := dy
  have dv : y ∣ V := by
    suffices hdiv : y ∣ V * x from h.prim.symm.dvd_of_dvd_mul_right hdiv
    rcases e with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [hI] at b
    · exact ⟨P * i - 3 * U, by linarith⟩
    exact ⟨i * x + R - 3 * U, by linarith⟩
  obtain ⟨t, hV⟩ := dv
  have ct : IsCoprime t U := by
    obtain ⟨u, v, hu⟩ := m.ir
    rw [hV] at hu
    exact ⟨u * y, v, by linarith⟩
  have f : ((I * x + R * y) ^ 2 + (P * I) ^ 2) * P - 2 * x * (I * x + R * y) * (P * I) =
      P * y ^ 2 * (U ^ 2 + V ^ 2) := by
    linear_combination -P * I ^ 2 * h.norm + P * y ^ 2 * nr - P * y ^ 2 * m.eq
  have g : P * (x ^ 2 - y ^ 2) * t ^ 2 + 2 * x * (3 * P - 2 * x) * U * t + 12 * (P - x) * U ^ 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hy)
    rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, hV] at f <;> linarith only [f]
  refine ⟨i, t, hI, hV, ct, g, ?_, ?_⟩
  · have hc : IsCoprime U (t ^ 2) := ct.symm.pow_right
    exact hc.dvd_of_dvd_mul_right (show U ∣ P * (x ^ 2 - y ^ 2) * t ^ 2 from
      ⟨-2 * x * (3 * P - 2 * x) * t - 12 * (P - x) * U, by linarith⟩)
  have hc : IsCoprime t (U ^ 2) := ct.pow_right
  exact hc.dvd_of_dvd_mul_right (show t ∣ 12 * (P - x) * U ^ 2 from
    ⟨-P * (x ^ 2 - y ^ 2) * t - 2 * x * (3 * P - 2 * x) * U, by linarith⟩)

end Teorema3941RepartoInverso
