import Mathlib.Tactic.Module

namespace VectorBalance

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A zero combination with coefficients summing to zero remains zero after
expressing its vectors relative to the first point. -/
theorem recentre {a b c d : R} {A B C D : M} (hs : a + b + c + d = 0)
    (hv : a • A + b • B + c • C + d • D = 0) :
    b • (B - A) + c • (C - A) + d • (D - A) = 0 := by
  calc
    _ = (a • A + b • B + c • C + d • D) - (a + b + c + d) • A := by module
    _ = 0 := by rw [hv, hs, zero_smul, sub_self]

/-- Move the last two terms of a vanishing combination to the other side. -/
theorem split {a b c d : R} {A B C D : M}
    (hv : a • A + b • B + c • C + d • D = 0) :
    a • A + b • B = (-c) • C + (-d) • D := by
  apply sub_eq_zero.mp
  calc
    _ = a • A + b • B + c • C + d • D := by module
    _ = 0 := hv

/-- Negating the coefficients preserves a vanishing combination. -/
theorem negate {a b c d : R} {A B C D : M}
    (hv : a • A + b • B + c • C + d • D = 0) :
    (-a) • A + (-b) • B + (-c) • C + (-d) • D = 0 := by
  calc
    _ = -(a • A + b • B + c • C + d • D) := by module
    _ = 0 := by rw [hv, neg_zero]

end VectorBalance
