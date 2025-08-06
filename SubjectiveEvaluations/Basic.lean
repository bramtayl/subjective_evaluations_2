import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Tactic

def indifferent (u : ℝ → ℝ) (x₁ x₂) := u x₂ - u x₁ = 0
def strongly_prefers (u : ℝ → ℝ) (x₂ x₁) := 0 < u x₂ - u x₁

def pareto (uₛ : ℝ → ℝ → ℝ) u := (∀ x₁ x₂ : ℝ,
  ((∀ xₛ : ℝ, strongly_prefers (uₛ xₛ) x₂ x₁) →
    strongly_prefers u x₂ x₁) ∧
  ((∀ xₛ, indifferent (uₛ xₛ) x₁ x₂) → indifferent u x₁ x₂))

def self_determination (uₛ : ℝ → ℝ → ℝ) x := uₛ x x

def interaction (z a b aₛ bₛ c xₛ x : ℝ) := z * x * xₛ + a * x^2 + b * x + aₛ * xₛ^2 + bₛ * xₛ + c

theorem squared_deriv (a b : ℝ) :
  deriv (fun x ↦ x * (a + b * x)) = (2 * b * · + a) := by
  change deriv ((·) * ((fun _ ↦ a) + (fun _ ↦ b) * (·))) = (2 * b * · + a)
  ext
  simp_all
  ring

theorem partial_x_s (z a b aₛ bₛ c x : ℝ) :
  let f := interaction z a b aₛ bₛ c
  deriv (f · x) = (2 * aₛ * · + bₛ + z * x) := by
  have h xₛ: interaction z a b aₛ bₛ c xₛ x =
    a * x^2 + b * x + c + xₛ * (bₛ + z * x + aₛ * xₛ) := by
    rw [interaction]
    ring
  simp_all [squared_deriv]
  ext
  ring

theorem partial_x (z a b aₛ bₛ c xₛ : ℝ) :
  let f := interaction z a b aₛ bₛ c
  deriv (f xₛ ·) = (2 * a * · + b + z * xₛ) := by
  have h x: interaction z a b aₛ bₛ c xₛ x =
    aₛ * xₛ * xₛ + bₛ * xₛ + c + x * (b + z * xₛ + a * x) := by
    simp_all [interaction]
    ring
  simp_all [squared_deriv]
  ext
  ring

theorem deriv_linear (a b : ℝ) : deriv (a + b * ·) = (fun _ => b) := by
  change deriv ( (fun _ ↦ a) + (fun _ ↦ b) * (·) ) = (fun _ => b)
  ext
  simp_all

theorem partial_x_x_s (z a b aₛ bₛ c x : ℝ) :
  let f := interaction z a b aₛ bₛ c
  deriv (fun xₛ => deriv (f xₛ ·) x) = (fun _ => z) := by
  simp_all only [partial_x, deriv_linear]

theorem subjective_diff z a b aₛ bₛ c xₛ x₁ x₂ :
  let f := interaction z a b aₛ bₛ c
  (f xₛ x₂) - (f xₛ x₁) = (x₂ - x₁) * (a * (x₁ + x₂) + b + z * xₛ) := by
  simp_all [interaction]
  ring

theorem reflexive_diff z a b aₛ bₛ c x₁ x₂ :
  let f := interaction z a b aₛ bₛ c
  (self_determination f x₂) - (self_determination f x₁) =
  (x₂ - x₁) * ((a + aₛ + z) * (x₁ + x₂) + (b + bₛ)) := by
  simp_all [self_determination, interaction]
  ring

theorem replace_average_and_difference (h : ℝ → ℝ → Prop) :
  ((∀ x₁ x₂, h ((x₁ + x₂)/2) (x₂ - x₁))) ↔ (∀ x dx, h x dx) := by
  · constructor
    · intro h₂ x dx
      specialize h₂ (x - dx/2) (x + dx/2)
      ring_nf at h₂
      assumption
    · intro h₂ x₁ x₂
      specialize h₂ ((x₁ + x₂)/2) (x₂ - x₁)
      assumption

theorem sign_equals (a a' : ℝ) :
  (0 < a → 0 < a') ∧ (a < 0 → a' < 0) ∧ (a = 0 → a' = 0) ↔ a.sign = a'.sign := by
  have h: a ≤ 0 ∧ a ≥ 0 ↔ a = 0 := by exact antisymm_iff
  have h₂: a' ≤ 0 ∧ a' ≥ 0 ↔ a' = 0 := by exact antisymm_iff
  rw [Real.sign, Real.sign]
  split_ifs
  all_goals {simp_all [Ne.symm, ne_of_lt, lt_asymm]}

theorem reorder_mul (a b c : ℝ) : a * b * c = (b * (a * c)) := by
  ring

theorem switch_neg_neg {a b : ℝ} (h : a < 0) : 0 < a * b ↔ b < 0 := by
  constructor
  all_goals {intro h₂; nlinarith}

theorem remove_dx (a a' : ℝ) :
  (∀ dx, (0 < dx * a → 0 < dx * a') ∧ (dx = 0 ∨ a = 0 → dx = 0 ∨ a' = 0)) ↔
  (0 < a → 0 < a') ∧ (a < 0 → a' < 0) ∧ (a = 0 → a' = 0) := by
  constructor
  · intro h
    have h₂ := h 1
    have h₃ := h (-1)
    simp_all
  · intro h dx
    obtain dx_neg | dx_0 | dx_pos := lt_trichotomy dx 0
    all_goals {simp_all [switch_neg_neg, Ne.symm, ne_of_gt]}

theorem not_always_positive (dx a z : ℝ) (h : dx ≠ 0) (h₂ : z ≠ 0) :
  ¬(∀xₛ, 0 < dx * (a + z * xₛ)) := by
  simp
  use (-(a + 1 / dx) / z)
  field_simp
  ring_nf
  field_simp

theorem not_always_zero (a z : ℝ) (h : z ≠ 0) :
  ¬(∀xₛ, a + z * xₛ = 0) := by
  simp
  use (-(a + 1) / z)
  field_simp

theorem double_half (a : ℝ) : a = 2 * (a / 2) := by ring

theorem diagonal_deriv (z a b aₛ bₛ c x) :
  let f := interaction z a b aₛ bₛ c
  deriv (f x ·) x + deriv (f · x) x =
    2 * (a + aₛ) * x + (b + bₛ) + 2 * z * x := by
  simp_all [partial_x, partial_x_s]
  ring

theorem interaction_conditions (z a b aₛ bₛ c : ℝ) :
  let f := interaction z a b aₛ bₛ c
  pareto f (self_determination f) ↔
  ∀x,
    deriv (fun xₛ => deriv (f xₛ ·) x) x ≠ 0 ∨
    (deriv (f x ·) x).sign =
    (deriv (f x ·) x + deriv (f · x) x).sign := by
  simp_all [partial_x_x_s, diagonal_deriv,
    pareto,
    strongly_prefers, indifferent,
    subjective_diff, reflexive_diff]
  simp_all [partial_x]
  set a' := a + aₛ
  set b' := b + bₛ
  conv in ∀ (x₁ x₂ : ℝ), _ =>
    intro x₁ x₂
    rw [double_half (x₁ + x₂)]
  rw [replace_average_and_difference fun x dx =>
    ((∀xₛ, 0 < dx * (a * (2 * x) + b + z * xₛ)) → 0 < dx * ((a' + z) * (2 * x) + b')) ∧
    ((∀xₛ, dx = 0 ∨ a * (2 * x) + b + z * xₛ = 0) → dx = 0 ∨ (a' + z) * (2 * x) + b' = 0)
  ]
  by_cases is_z_0 : z = 0
  · simp_all [remove_dx, sign_equals, reorder_mul]
  · simp_all
    intro x dx
    by_cases dx_0 : dx = 0
    · simp_all
    · simp_all [not_always_positive, not_always_zero]
