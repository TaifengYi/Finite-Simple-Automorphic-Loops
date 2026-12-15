module

public import Palomar.OrbitData
public import Palomar.Cartesian
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Conjugacy classes in a product of groups

The inner conjugacy class of an automorphism fixing every factor is canonically
a Cartesian product. An automorphism permuting factors acts on the letters of
that product by conjugation through the corresponding factor isomorphisms.
-/

@[expose] public section

namespace Palomar

open Equiv

variable {Q I : Type*}

/-- An automorphism permutes the factors if each output is obtained by a
factor isomorphism, with the inputs read in some permuted order. -/
def PermutesFactors (K : I → Type*) [∀ i, Group (K i)] (a : MulAut (∀ i, K i)) : Prop :=
  ∃ σ : Perm I, ∀ i, ∃ p : K (σ i) ≃* K i, ∀ t, a t i = p (t (σ i))

namespace Multiple

variable {K : I → Type*} [∀ i, Group (K i)]
variable (j : ∀ i, MulAut (K i))

/-- A tuple of conjugates, regarded as an automorphism of the product. -/
def bundle (c : ∀ i, innerClass (j i)) : MulAut (∀ i, K i) :=
  MulEquiv.piCongrRight (fun i => (c i).val)

theorem bundle_injective : Function.Injective (bundle j) := by
  classical
  intro a b hab
  funext i
  apply Subtype.ext
  ext z
  have h := congrArg (fun g : MulAut (∀ i, K i) => g (Function.update 1 i z) i) hab
  simpa [bundle] using h

variable {j₀ : MulAut (∀ i, K i)} {d : Q → MulAut (∀ i, K i)}

/-- Equality of the two orbits, with no faithfulness or simplicity needed. -/
theorem range_bundle (hj : ∀ t i, j₀ t i = j i (t i)) :
    Set.range (bundle j) = innerClass j₀ := by
  have key (k : ∀ i, K i) (t : ∀ i, K i) (i : I) :
      (MulAut.conj k * j₀ * (MulAut.conj k)⁻¹) t i =
        (MulAut.conj (k i) * j i * (MulAut.conj (k i))⁻¹) (t i) := by
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_inv_apply,
      Pi.mul_apply, Pi.inv_apply, hj]
  ext a
  constructor
  · rintro ⟨c, rfl⟩
    have hex : ∀ i, ∃ k : K i,
        MulAut.conj k * j i * (MulAut.conj k)⁻¹ = (c i).val := fun i => (c i).property
    choose k hk using hex
    refine ⟨k, ?_⟩
    ext t i
    rw [key, hk]
    rfl
  · rintro ⟨k, rfl⟩
    refine ⟨fun i => ⟨_, k i, rfl⟩, ?_⟩
    ext t i
    exact (key k t i).symm

/-- The bijection between the given orbit and the product of the factor classes. -/
theorem exists_chart (hj : ∀ t i, j₀ t i = j i (t i)) (hi : Function.Injective d)
    (hr : Set.range d = innerClass j₀) :
    ∃ e : Q ≃ ∀ i, innerClass (j i), ∀ x t i, d x t i = (e x i).val (t i) := by
  let r := Set.equivOfEq (hr.trans (range_bundle j hj).symm)
  let e := (Equiv.ofInjective d hi).trans
    (r.trans (Equiv.ofInjective (bundle j) (bundle_injective j)).symm)
  refine ⟨e, fun x t i => ?_⟩
  have h : bundle j (e x) = d x :=
    Equiv.apply_ofInjective_symm (bundle_injective j) (r (Equiv.ofInjective d hi x))
  rw [← h]
  rfl

variable {j} {e : Q ≃ ∀ i, innerClass (j i)}
variable (hd : ∀ x t i, d x t i = (e x i).val (t i))
variable {a : MulAut (∀ i, K i)} {x y : Q} {i k : I}

include hd in
/-- Intertwining on individual factors. -/
theorem intertwine (hxy : d y = a * d x * a⁻¹) (p : K k ≃* K i)
    (hp : ∀ t, a t i = p (t k)) (z : K k) :
    (e y i).val (p z) = p ((e x k).val z) := by
  classical
  have eq : d y * a = a * d x := by rw [hxy, mul_assoc, inv_mul_cancel, mul_one]
  have h := congrArg (fun g : MulAut (∀ i, K i) => g (Function.update 1 k z) i) eq
  simpa only [MulAut.mul_apply, hd, hp, Function.update_self] using h

include hd in
theorem conjugate_coord (hxy : d y = a * d x * a⁻¹) (p : MulAut (K i))
    (hp : ∀ t, a t i = p (t i)) :
    (e y i).val = p * (e x i).val * p⁻¹ := by
  ext z
  simpa only [MulAut.apply_inv_self, MulAut.mul_apply] using
    intertwine hd hxy p hp (p⁻¹ z)

variable {g : Perm Q} (hg : ∀ x, d (g x) = a * d x * a⁻¹)

include hd hg in
theorem coord_iff (p : K k ≃* K i) (hp : ∀ t, a t i = p (t k)) (x y : Q) :
    e (g x) i = e (g y) i ↔ e x k = e y k := by
  constructor
  · intro h
    apply Subtype.ext
    ext z
    apply p.injective
    rw [← intertwine hd (hg x) p hp, ← intertwine hd (hg y) p hp, h]
  · intro h
    apply Subtype.ext
    ext z
    obtain ⟨w, rfl⟩ := p.surjective z
    rw [intertwine hd (hg x) p hp, intertwine hd (hg y) p hp, h]

include hd hg in
theorem permutes (ha : PermutesFactors K a) : Cartesian.Permutes e g := by
  obtain ⟨σ, hσ⟩ := ha
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨p, hp⟩ := hσ i
  exact coord_iff hd hg p hp

include hd hg in
/-- If the induced action is coordinatewise, the restriction to any one
class is conjugation by an automorphism of the corresponding factor. -/
theorem conjugator (L : Loop Q) (ha : PermutesFactors K a)
    (hc : Cartesian.Coordinatewise e g) (i : I) :
    ∃ p : MulAut (K i), ∀ x, (e (g x) i).val = p * (e x i).val * p⁻¹ := by
  rcases subsingleton_or_nontrivial (innerClass (j i)) with hs | hn
  · refine ⟨1, fun x => ?_⟩
    rw [Subsingleton.elim (e (g x) i) (e x i)]
    simp
  obtain ⟨σ, hσ⟩ := ha
  have hfix : σ i = i := by
    obtain ⟨p, hp⟩ := hσ i
    exact (L.coord_eq_of_same_partition e
      (fun x y => (hc i x y).symm.trans (coord_iff hd hg p hp x y))).symm
  have hfactor := hσ i
  rw [hfix] at hfactor
  obtain ⟨p, hp⟩ := hfactor
  exact ⟨p, fun x => conjugate_coord hd (hg x) p hp⟩

end Multiple
end Palomar
