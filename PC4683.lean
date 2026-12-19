import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resonant transport for a two-oscillator Hamiltonian

Angles are lifted to the real line. The commutator uses the ideal constant
twist on the transport region. These lemmas do not formalize the deformation
of complex structure.
-/
noncomputable section
namespace ResonantTransport

open Real

structure Point where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def phase (p q : ℝ) (z : Point) : ℝ := 2 * (p * z.x + q * z.y)
def energy (r : ℝ) (z : Point) : ℝ := z.u - r * z.v
def shift (r s : ℝ) (z : Point) : Point :=
  ⟨z.x, z.y, z.u + r*s, z.v + s⟩
def shear (p q c : ℝ) (z : Point) : Point :=
  shift (p/q) (c * sin (phase p q z)) z
def twist (s : ℝ) (z : Point) : Point :=
  ⟨z.x, z.y + s, z.u, z.v⟩
def step (p q c : ℝ) (z : Point) : Point :=
  twist (-(π / (2*q))) (shear p q (-c) (twist (π / (2*q)) (shear p q c z)))

theorem preserve (r s : ℝ) (z : Point) :
    energy r (shift r s z) = energy r z := by
  simp only [shift, energy]
  ring

/-- Equation (7) on the complex domain. The factor χ can depend arbitrarily
on the point. Only the parallelism of the two action displacements is used. -/
theorem energy_increment (u v α β s χ : ℂ) :
    ((u + χ * (α*s)) - β * (v + χ*s)) - (u - α*v) =
      (α - β) * (v + χ*s) := by
  ring

theorem phase_flip (p q : ℝ) (hq : 0 < q) (z : Point) :
    phase p q (twist (π / (2*q)) z) = phase p q z + π := by
  simp only [phase, twist]
  field_simp
  ring

theorem commutator (p q c : ℝ) (hq : 0 < q) (z : Point) :
    step p q c z = shift (p/q) (2*c * sin (phase p q z)) z := by
  unfold step shear
  rw [phase_flip p q hq, sin_add_pi]
  change twist _ (shift _ (-c * -sin (phase p q z)) _) = _
  simp only [twist, shift, Point.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> ring

def repeatStep (p q c : ℝ) (z : Point) : ℕ → Point
  | 0 => z
  | n+1 => step p q c (repeatStep p q c z n)

theorem transport (p q c : ℝ) (hq : 0 < q) (z : Point) (n : ℕ) :
    repeatStep p q c z n = shift (p/q) (n * (2*c) * sin (phase p q z)) z := by
  induction n with
  | zero => simp [repeatStep, shift]
  | succ n ih =>
    rw [repeatStep, commutator p q c hq, ih, Nat.cast_succ]
    simp only [shift, phase, Point.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> ring

/-- Before the next twist, the positive transport phase has completed
exactly one more half step than at the start of the commutator. -/
theorem intermediate (p q c : ℝ) (hq : 0 < q) (z : Point)
    (h : sin (phase p q z) = 1) (j : ℕ) :
    shear p q c (repeatStep p q c z j) = shift (p/q) ((2*j+1)*c) z := by
  rw [transport p q c hq, h]
  simp only [shear, shift, phase, show sin (2 * (p * z.x + q * z.y)) = 1 from h,
    Point.mk.injEq]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> ring

theorem in_segment (a b : ℝ) (hab : a ≤ b) (n j : ℕ) (hj : j < n) :
    let c := (b-a)/(2*(n:ℝ))
    a ≤ a + 2*j*c ∧ a + 2*j*c ≤ a + (2*j+1)*c ∧
      a + (2*j+1)*c ≤ a + 2*((j:ℝ)+1)*c ∧ a + 2*((j:ℝ)+1)*c ≤ b := by
  intro c
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hj' : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have he : 2 * (n:ℝ) * c = b - a := by
    unfold c
    field_simp
  have hjc := mul_le_mul_of_nonneg_right hj' hc
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hc
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def ray (r a : ℝ) : Point := ⟨0, 0, r*a, a⟩
def flow (α t : ℝ) (z : Point) : Point := ⟨z.x + t, z.y - α*t, z.u, z.v⟩

theorem initial_rest (p q a c : ℝ) (hq : 0 < q) (n : ℕ) :
    repeatStep p q c (ray (p/q) a) n = ray (p/q) a := by
  rw [transport p q c hq]
  simp [ray, shift, phase]

/-- A positive time on the slightly detuned torus connects the two actions. -/
theorem escape_pair (p q α a b : ℝ) (hq : 0 < q) (hα : α < p/q)
    (n : ℕ) (hn : 0 < n) :
    let c := (b-a) / (2*(n:ℝ))
    let z := ray (p/q) a
    repeatStep p q c z n = z ∧ ∃ t : ℝ, 0 < t ∧
      repeatStep p q c (flow α t z) n = flow α t (ray (p/q) b) := by
  dsimp only
  refine ⟨initial_rest p q a _ hq n, ?_⟩
  have h : 0 < p - α*q := sub_pos.mpr ((lt_div_iff₀ hq).mp hα)
  let t := π / (4 * (p - α*q))
  have ht : 0 < t := div_pos pi_pos (mul_pos (by norm_num) h)
  have hp : phase p q (flow α t (ray (p/q) a)) = π/2 := by
    simp only [phase, flow, ray, t]
    field_simp
    ring
  refine ⟨t, ht, ?_⟩
  rw [transport p q _ hq, hp, sin_pi_div_two]
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [shift, ray, flow, Point.mk.injEq]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> field_simp <;> ring

def sympl (v w : Point) : ℝ := v.x*w.u + v.y*w.v - w.x*v.u - w.y*v.v

def vertical (a b d : ℝ) (v : Point) : Point :=
  ⟨v.x, v.y, v.u + a*v.x + b*v.y, v.v + b*v.x + d*v.y⟩

def horizontal (a b d : ℝ) (v : Point) : Point :=
  ⟨v.x + a*v.u + b*v.v, v.y + b*v.u + d*v.v, v.u, v.v⟩

theorem shear_symplectic (a b d : ℝ) (v w : Point) :
    sympl (vertical a b d v) (vertical a b d w) = sympl v w := by
  simp only [sympl, vertical]
  ring

theorem twist_symplectic (a b d : ℝ) (v w : Point) :
    sympl (horizontal a b d v) (horizontal a b d w) = sympl v w := by
  simp only [sympl, horizontal]
  ring

#print axioms preserve
#print axioms energy_increment
#print axioms phase_flip
#print axioms commutator
#print axioms transport
#print axioms intermediate
#print axioms in_segment
#print axioms initial_rest
#print axioms escape_pair
#print axioms shear_symplectic
#print axioms twist_symplectic


/-- Cubic used to separate the transition region from the orbit. -/
def cut (z : ℂ) : ℂ := 3*z^2 - 2*z^3

theorem reflection (z : ℂ) : 1 - cut z = cut (1-z) := by
  unfold cut
  ring

theorem contraction (z : ℂ) (hz : ‖z‖ ≤ 1/8) :
    ‖cut z‖ ≤ ‖z‖ / 2 := by
  have h₁ : ‖(3:ℂ) - 2*z‖ ≤ 4 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    norm_num
    linarith
  rw [show cut z = z * (z * (3 - 2*z)) by unfold cut; ring, norm_mul, norm_mul]
  have hz' : ‖z‖ * ‖(3:ℂ) - 2*z‖ ≤ 1/2 :=
    (mul_le_mul hz h₁ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hz' (norm_nonneg z)

theorem decay (z : ℂ) (hz : ‖z‖ ≤ 1/8) (n : ℕ) :
    ‖cut^[n] z‖ ≤ ‖z‖ / 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← div_div]
    have hb : ‖cut^[n] z‖ ≤ 1/8 :=
      ih.trans ((div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans hz)
    exact (contraction _ hb).trans (div_le_div_of_nonneg_right ih (by norm_num))

theorem approach_one (z : ℂ) (hz : ‖1-z‖ ≤ 1/8) (n : ℕ) :
    ‖1 - cut^[n] z‖ ≤ ‖1-z‖ / 2^n := by
  have h : 1 - cut^[n] z = cut^[n] (1-z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', reflection, ih,
                         Function.iterate_succ_apply']
  rw [h]
  exact decay (1-z) hz n

#print axioms reflection
#print axioms contraction
#print axioms decay
#print axioms approach_one
end ResonantTransport
