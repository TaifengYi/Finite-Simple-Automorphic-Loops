module

public import Palomar.Ternary

/-!
# Products of ternary operators with one argument in common

The first step promotes the given vanishing identity to every placement
of the common argument. The second step uses the maps `1 + D a b` to
show that each `D a b` is a derivation.
-/

@[expose] public section

namespace Palomar.Ternary

variable {V : Type*} [AddCommGroup V]

/-- Symmetrizing in the two arguments gives the alternating operator
`d(a,b) c = D(a,c) b`. -/
def delta (D : V → V → AddMonoid.End V) (a b : V) : AddMonoid.End V := D a b + D b a

namespace Laws

variable {M : Set V} {D : V → V → AddMonoid.End V} (h : Laws M D)

local notation "d" => delta D

theorem add_apply (f g : AddMonoid.End V) (x : V) : (f + g) x = f x + g x := rfl

theorem mul_apply (f g : AddMonoid.End V) (x : V) : (f * g) x = f (g x) := rfl

theorem delta_comm (a b : V) : d a b = d b a := add_comm _ _

include h

theorem two_end (A : AddMonoid.End V) : A + A = 0 := AddMonoidHom.ext fun x => h.two (A x)

theorem span_induction (P : V → Prop) (hm : ∀ x ∈ M, P x) (hz : P 0)
    (hp : ∀ x y, P x → P y → P (x + y)) (v : V) : P v := by
  have hv : v ∈ AddSubgroup.closure M := by rw [h.span]; trivial
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact hm x hx
  | zero => exact hz
  | add x y _ _ hx hy => exact hp x y hx hy
  | neg x _ hx =>
    rw [← add_eq_zero_iff_eq_neg.mp (h.two x)]
    exact hx

theorem zero_left (x : V) : D 0 x = 0 := by
  simpa only [zero_add, h.two_end] using h.add_left 0 0 x

theorem zero_right (x : V) : D x 0 = 0 := by
  simpa only [zero_add, h.two_end] using h.add_right x 0 0

theorem delta_apply (a b c : V) : d a b c = D a c b := h.jacobi a b c

theorem delta_add (a b c : V) : d a (b + c) = d a b + d a c := by
  rw [delta, h.add_left, h.add_right, delta, delta]
  abel

theorem delta_zero (a : V) : d a 0 = 0 := by
  rw [delta, h.zero_left, h.zero_right, zero_add]

theorem right_diag {a : V} (ha : a ∈ M) (b : V) : D b a a = 0 := by
  rw [h.flip, h.diag a ha, AddMonoid.End.zero_apply]

/-- `D a t (D b a c) = 0` is the original vanishing law pointwise. -/
theorem mixed_zero {a : V} (ha : a ∈ M) (b c t : V) : D a t (D b a c) = 0 := by
  rw [← mul_apply, h.zero_comp a ha, AddMonoid.End.zero_apply]

theorem delta_image_right {a : V} (ha : a ∈ M) (b c : V) : d a (D b a c) = 0 := by
  ext t
  rw [h.delta_apply, h.mixed_zero ha, AddMonoid.End.zero_apply]

/-- The sum of an element of `M` and the value of a symmetrized operator
on it is again in `M`. -/
theorem delta_map {a b c : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    c + d a b c ∈ M := by
  have hu := h.mapM a ha b hb _ (h.mapM b hb a ha c hc)
  rw [map_add, h.mixed_zero ha, add_zero, add_assoc, add_comm (D b a c)] at hu
  exact hu

private theorem diag_sum {a u : V} (ha : a ∈ M) (hu : a + u ∈ M) :
    d a u + D u u = 0 := by
  have he := h.diag _ hu
  rw [h.add_left, h.add_right, h.add_right, h.diag a ha, zero_add, ← add_assoc] at he
  exact he

theorem diag_image {a b c : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    D (D a b c) (D a b c) = 0 := by
  have hu := h.delta_map ha hc hb
  rw [h.delta_apply] at hu
  have he := h.diag_sum hb hu
  rwa [h.delta_image_right hb, zero_add] at he

private theorem delta_image_aux {a b c : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    d a (D a b c) = 0 := by
  have hu := h.mapM c hc b hb a ha
  rw [h.flip c] at hu
  have he := h.diag_sum ha hu
  rwa [h.diag_image ha hb hc, add_zero] at he

theorem delta_image_left {a : V} (ha : a ∈ M) (b c : V) :
    d a (D a b c) = 0 := by
  refine h.span_induction (fun b => d a (D a b c) = 0) ?_ ?_ ?_ b
  · intro b hb
    refine h.span_induction (fun c => d a (D a b c) = 0) ?_ ?_ ?_ c
    · exact fun _ hc => h.delta_image_aux ha hb hc
    · rw [map_zero, h.delta_zero]
    · intro x y hx hy
      rw [map_add, h.delta_add, hx, hy, add_zero]
  · rw [h.zero_right, AddMonoid.End.zero_apply, h.delta_zero]
  · intro x y hx hy
    rw [h.add_right, add_apply, h.delta_add, hx, hy, add_zero]

/-- First common argument. -/
theorem left_left {a : V} (ha : a ∈ M) (b c : V) : D a b * D a c = 0 := by
  ext t
  rw [mul_apply, ← h.delta_apply, h.delta_image_left ha, AddMonoid.End.zero_apply,
    AddMonoid.End.zero_apply]

/-- The linear maps `1 + D a b` are involutions. -/
theorem one_add_square {a : V} (ha : a ∈ M) (b : V) :
    (1 + D a b) * (1 + D a b) = 1 := by
  rw [mul_add, mul_one, add_mul, one_mul, h.left_left ha, add_zero, add_assoc,
    h.two_end, add_zero]

theorem conjugate {a b : V} (ha : a ∈ M) (hb : b ∈ M) (x y : V) :
    D (x + D a b x) (y + D a b y) = (1 + D a b) * D x y * (1 + D a b) := by
  have he : D (x + D a b x) (y + D a b y) * (1 + D a b) = (1 + D a b) * D x y :=
    AddMonoidHom.ext fun z => h.mapD a ha b hb x y z
  rw [← he, mul_assoc, h.one_add_square ha, mul_one]

private theorem delta_annihilates {a b x : V} (ha : a ∈ M) (hb : b ∈ M)
    (hx : D a b x = 0) (hl : ∀ y, D x y * D a b = 0) (hr : ∀ y, D a b * D x y = 0)
    (t : V) : d x t * D a b = 0 := by
  ext y
  have he := h.conjugate ha hb x y
  rw [hx, add_zero, h.add_right, add_mul, one_mul, hr, add_zero, mul_add, mul_one, hl,
    add_zero, add_eq_left] at he
  rw [mul_apply, h.delta_apply, he, AddMonoid.End.zero_apply, AddMonoid.End.zero_apply]

/-- The other two placements follow by conjugating the identities already proved. -/
theorem right_left {a : V} (ha : a ∈ M) (b c : V) : D b a * D a c = 0 := by
  refine h.span_induction (fun z => D b a * D a z = 0) ?_ ?_ ?_ c
  · intro z hz
    have he := h.delta_annihilates ha hz (h.alt a z)
      (fun y => h.left_left ha y z) (fun y => h.left_left ha z y) b
    rwa [delta, add_mul, h.left_left ha, zero_add] at he
  · rw [h.zero_right, mul_zero]
  · intro x y hx hy
    rw [h.add_right, mul_add, hx, hy, add_zero]

theorem right_right {a : V} (ha : a ∈ M) (b c : V) : D b a * D c a = 0 := by
  refine h.span_induction (fun z => D b a * D z a = 0) ?_ ?_ ?_ c
  · intro z hz
    have he := h.delta_annihilates hz ha (h.right_diag ha z)
      (fun y => h.zero_comp a ha y z) (fun y => h.right_left ha z y) b
    rwa [delta, add_mul, h.zero_comp a ha, zero_add] at he
  · rw [h.zero_left, mul_zero]
  · intro x y hx hy
    rw [h.add_left, mul_add, hx, hy, add_zero]

theorem shifted_first {b : V} (hb : b ∈ M) (a x : V) :
    D (a + D a b x) b = D a b := by
  have hz : D b (D a b x) = 0 := by
    ext t
    rw [← h.delta_apply, ← mul_apply, delta, add_mul, h.zero_comp b hb, h.right_right hb,
      add_zero, AddMonoid.End.zero_apply, AddMonoid.End.zero_apply]
  have hi := h.delta_image_right hb a x
  rw [delta, hz, zero_add] at hi
  rw [h.add_left, hi, add_zero]

private theorem shift_zero {a b x : V} (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (t : V) :
    D (D a b x) t * D a b = 0 ∧ D t (D a b x) * D a b = 0 := by
  have hu : a + D a b x ∈ M := by
    rw [h.flip]
    exact h.mapM _ hx _ hb _ ha
  have h₁ := h.left_left hu t b
  have h₂ := h.right_left hu t b
  rw [h.shifted_first hb, h.add_left, add_mul, h.left_left ha, zero_add] at h₁
  rw [h.shifted_first hb, h.add_right, add_mul, h.right_left ha, zero_add] at h₂
  exact ⟨h₁,h₂⟩

theorem image_zero {a b x : V} (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (y : V) :
    D (D a b x) (D a b y) = 0 := by
  ext t
  rw [← h.delta_apply, ← mul_apply, delta, add_mul, (h.shift_zero ha hb hx t).1,
    (h.shift_zero ha hb hx t).2, add_zero, AddMonoid.End.zero_apply, AddMonoid.End.zero_apply]

private theorem derivation_aux {a b x y : V} (ha : a ∈ M) (hb : b ∈ M)
    (hx : x ∈ M) (hy : y ∈ M) :
    D a b * D x y + D x y * D a b = D (D a b x) y + D x (D a b y) := by
  have he : D (x + D a b x) (y + D a b y) * (1 + D a b) = (1 + D a b) * D x y :=
    AddMonoidHom.ext fun z => h.mapD a ha b hb x y z
  rw [h.add_left, h.add_right, h.add_right, h.image_zero ha hb hx, add_zero, mul_add, mul_one,
    add_mul, add_mul, (h.shift_zero ha hb hx y).1, (h.shift_zero ha hb hy x).2, add_zero,
    add_zero, add_mul, one_mul, add_assoc, add_assoc, add_right_inj] at he
  rw [← he]
  calc
    _ = (D (D a b x) y + D x (D a b y)) + (D x y * D a b + D x y * D a b) := by abel
    _ = _ := by rw [h.two_end, add_zero]

private theorem derivation_M {a b : V} (ha : a ∈ M) (hb : b ∈ M) (x y : V) :
    D a b * D x y + D x y * D a b = D (D a b x) y + D x (D a b y) := by
  refine h.span_induction (fun x =>
    D a b * D x y + D x y * D a b = D (D a b x) y + D x (D a b y)) ?_ ?_ ?_ x
  · intro x hx
    refine h.span_induction (fun y =>
      D a b * D x y + D x y * D a b = D (D a b x) y + D x (D a b y)) ?_ ?_ ?_ y
    · exact fun _ hy => h.derivation_aux ha hb hx hy
    · simp only [h.zero_right, mul_zero, zero_mul, map_zero]
    · intro u v hu hv
      rw [h.add_right, mul_add, add_mul, add_add_add_comm, hu, hv, map_add, h.add_right,
        h.add_right, add_add_add_comm]
  · simp only [h.zero_left, mul_zero, zero_mul, map_zero]
  · intro u v hu hv
    rw [h.add_left, mul_add, add_mul, add_add_add_comm, hu, hv, map_add, h.add_left,
      h.add_left, add_add_add_comm]

/-- All ternary operators are derivations. This also gives the bracket
of two operators inside their additive span. -/
theorem derivation (a b x y : V) :
    D a b * D x y + D x y * D a b = D (D a b x) y + D x (D a b y) := by
  refine h.span_induction (fun a =>
    D a b * D x y + D x y * D a b = D (D a b x) y + D x (D a b y)) ?_ ?_ ?_ a
  · intro a ha
    refine h.span_induction (fun b =>
      D a b * D x y + D x y * D a b = D (D a b x) y + D x (D a b y)) ?_ ?_ ?_ b
    · exact fun _ hb => h.derivation_M ha hb x y
    · simp only [h.zero_right, h.zero_left, mul_zero, zero_mul, AddMonoid.End.zero_apply]
    · intro u v hu hv
      rw [h.add_right, add_mul, mul_add, add_add_add_comm, hu, hv, add_apply, add_apply,
        h.add_left, h.add_right, add_add_add_comm]
  · simp only [h.zero_right, h.zero_left, mul_zero, zero_mul, AddMonoid.End.zero_apply]
  · intro u v hu hv
    rw [h.add_left, add_mul, mul_add, add_add_add_comm, hu, hv, add_apply, add_apply,
      h.add_left, h.add_right, add_add_add_comm]

end Laws
end Palomar.Ternary
