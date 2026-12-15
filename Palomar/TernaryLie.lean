module

public import Palomar.TernaryProducts

/-!
# Centrality of the commutators of the alternating operators

Writing `d(a,b) = D a b + D b a`, the derivation law makes the commutator
`[d(a,b),d(c,e)]` symmetric in the four variables. Expanding a further
commutator then gives a three-term relation. Applying that relation to
three different triples of positions shows that the commutator is central.
No restriction on the characteristic other than `x + x = 0` is used.
-/

@[expose] public section

namespace Palomar.Ternary

variable {V : Type*} [AddCommGroup V]

/-- The commutator in characteristic two. -/
def bracket (A B : AddMonoid.End V) := A * B + B * A

def four (D : V → V → AddMonoid.End V) (a b c e : V) :=
  bracket (delta D a b) (delta D c e)

namespace Laws

variable {M : Set V} {D : V → V → AddMonoid.End V} (h : Laws M D)

local notation "d" => delta D
local notation "F" => four D

theorem bracket_add_left (A B C : AddMonoid.End V) :
    bracket (A + B) C = bracket A C + bracket B C := by
  simp only [bracket, add_mul, mul_add]
  abel

theorem bracket_add_right (A B C : AddMonoid.End V) :
    bracket A (B + C) = bracket A B + bracket A C := by
  simp only [bracket, add_mul, mul_add]
  abel

theorem bracket_comm (A B : AddMonoid.End V) : bracket A B = bracket B A := add_comm _ _

private theorem delta_def (a b : V) : d a b = D a b + D b a := rfl

theorem four_swap₁₂ (a b c e : V) : F a b c e = F b a c e := by
  rw [four, delta_comm a b]; rfl

theorem four_swap₃₄ (a b c e : V) : F a b c e = F a b e c := by
  rw [four, delta_comm c e]; rfl

private def pairTerm (D : V → V → AddMonoid.End V) (a b c e : V) :=
  D (delta D a b c) e + D (delta D a b e) c

local notation "K" => pairTerm D

private theorem pairTerm_comm (a b c e : V) : K a b c e = K a b e c := add_comm _ _

include h

theorem bracket_eq_zero_iff {A B : AddMonoid.End V} : bracket A B = 0 ↔ Commute A B := by
  rw [bracket, add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg.mp (h.two_end (B * A))]
  rfl

theorem bracket_delta (a b c e : V) :
    bracket (d a b) (D c e) = D (d a b c) e + D c (d a b e) := by
  rw [delta, bracket_add_left, bracket, bracket, h.derivation, h.derivation,
    add_apply, add_apply, h.add_left, h.add_right]
  abel

theorem four_expand (a b c e : V) :
    F a b c e = d (d a b c) e + d (d a b e) c := by
  rw [four, delta_def c e, bracket_add_right, h.bracket_delta, h.bracket_delta,
    delta_def (d a b c) e, delta_def (d a b e) c]
  abel

private theorem pairTerm_eq (a b c e : V) :
    K a b c e = D b (d a e c) + D a (d b c e) := by
  have hr := bracket_comm (D a c) (D b e)
  rw [bracket, bracket, h.derivation, h.derivation, ← h.delta_apply, ← h.delta_apply,
    ← h.delta_apply, ← h.delta_apply, delta_comm b a] at hr
  unfold pairTerm
  calc
    _ = (D (d a b c) e + D b (d a e c)) + D (d a b e) c + D b (d a e c) := by
      rw [add_assoc, add_comm (D (d a b e) c), ← add_assoc, add_assoc (D (d a b c) e),
        h.two_end, add_zero]
    _ = _ := by
      rw [hr, add_comm (D (d a b e) c), add_assoc _ (D (d a b e) c) (D (d a b e) c),
        h.two_end, add_zero, add_comm]

private theorem pairTerm_pair (a b c e : V) :
    K a c b e + K a e b c = D c (d a b e) + D e (d a b c) := by
  rw [pairTerm_comm, pairTerm_comm a e, h.pairTerm_eq, h.pairTerm_eq,
    delta_comm e c, add_add_add_comm, h.two_end, add_zero]

private theorem four_three (a b c e : V) :
    F a b c e = K a b c e + (K a c b e + K a e b c) := by
  rw [h.four_expand, h.pairTerm_pair]
  unfold pairTerm
  rw [delta_def (d a b c) e, delta_def (d a b e) c]
  abel

theorem four_swap₂₃ (a b c e : V) : F a b c e = F a c b e := by
  rw [h.four_three, h.four_three a c, pairTerm_comm a e c b]
  abel

/-- Fixing the last variable and varying three of the other positions
gives a relation among three triple commutators. -/
private theorem triple_relation (a b c e f g : V) :
    bracket (F a b c e) (d f g) + bracket (F a b c f) (d e g) +
      bracket (F a b e f) (d c g) = 0 := by
  rw [h.four_expand a b c e, h.four_expand a b c f, h.four_expand a b e f,
    bracket_add_left, bracket_add_left, bracket_add_left]
  change (F (d a b c) e f g + F (d a b e) c f g) +
    (F (d a b c) f e g + F (d a b f) c e g) +
    (F (d a b e) f c g + F (d a b f) e c g) = 0
  rw [h.four_swap₂₃ (d a b c) f e, h.four_swap₂₃ (d a b e) f c, h.four_swap₂₃ (d a b f) e c]
  generalize F (d a b c) e f g = X
  generalize F (d a b e) c f g = Y
  generalize F (d a b f) c e g = Z
  calc
    _ = (X + X) + (Y + Y) + (Z + Z) := by abel
    _ = 0 := by rw [h.two_end X, h.two_end Y, h.two_end Z, zero_add, zero_add]

/-- All commutators of the alternating operators commute with every
alternating operator. This argument allows repeated variables. -/
theorem four_central (a b c e f g : V) : Commute (F a b c e) (d f g) := by
  apply h.bracket_eq_zero_iff.mp
  have h₁ := h.triple_relation a b c e f g
  have h₂ := h.triple_relation c b a e f g
  have h₃ := h.triple_relation e b c a f g
  have he : bracket (F e b c f) (d a g) = bracket (F e b a f) (d c g) := by
    simp only [four_swap₁₂, h.four_swap₂₃] at h₁ h₂ ⊢
    exact add_left_cancel (h₂.trans h₁.symm)
  rw [he, add_assoc, h.two_end, add_zero] at h₃
  simpa only [four_swap₁₂, h.four_swap₂₃, four_swap₃₄] using h₃

end Laws
end Palomar.Ternary
