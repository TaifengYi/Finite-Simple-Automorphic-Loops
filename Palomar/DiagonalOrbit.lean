module

public import Palomar.DiagonalAction
public import Palomar.DiagonalTransfer
public import Palomar.MultipleFactors
import Mathlib.Tactic.Group

/-!
# Orbits of inversion on the simple direct factors

The involution induced by inversion on the indices has orbits of length one
or two. A label in one chosen coordinate of each orbit determines all its
coordinates. Conversely, these chosen letters can be prescribed independently.
Every alphabet has at least three letters.
-/

@[expose] public section

namespace Palomar.Diagonal

open Equiv

variable {Q I T : Type*} [Group T] {L : Loop Q} {ha : L.Automorphic}

/-- Data for the automorphism induced by inversion on the direct factors. -/
structure Pairing (A : Action L ha (I → T)) where
  p : Perm I
  τ : I → MulAut T
  eval : ∀ u i, A.J u i = τ i (u (p i))

namespace Action

variable (A : Action L ha (I → T))

/-- Possible letters in a coordinate of the label. -/
noncomputable def alphabet (i : I) : Set T := Set.range (fun x => A.label x i)

theorem three_letters [Finite T] [IsSimpleGroup T] (hna : ¬ IsMulCommutative T)
    (i : I) (hne : ∃ x, A.label x i ≠ 1) : 2 < Nat.card (A.alphabet i) := by
  classical
  obtain ⟨x, hx⟩ := hne
  let := Fintype.ofFinite (A.alphabet i)
  rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
  by_contra h
  have hc (y : Q) : Commute (A.label x i) (A.label y i) := by
    by_cases he : A.label y i = 1
    · rw [he]; exact Commute.one_right _
    by_cases he' : A.label x i = A.label y i
    · rw [he']
    exact (h ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩, ⟨1, L.e, by simp⟩,
      fun e => he' (congrArg Subtype.val e), fun e => hx (congrArg Subtype.val e),
      fun e => he (congrArg Subtype.val e)⟩).elim
  apply hx
  apply eq_one_of_commuting_conjugates hna hx
  intro t
  let u : I → T := fun _ => t
  have he : t * A.label x i * t⁻¹ =
      A.label (A.σ u x) i * (A.label (A.σ u L.e) i)⁻¹ := by
    rw [A.label_translate, A.label_apply]
    simp only [Pi.mul_apply, Pi.inv_apply, u]
    group
  rw [he]
  exact (hc _).mul_right (hc _).inv_right

end Action

namespace Pairing

variable {A : Action L ha (I → T)} (C : Pairing A)

theorem exists_pairing [Finite I] [IsSimpleGroup T] (A : Action L ha (I → T))
    (hna : ¬ IsMulCommutative T) : Nonempty (Pairing A) := by
  obtain ⟨p, hp⟩ := simple_permutesFactors hna A.J
  choose τ hτ using hp
  exact ⟨⟨p, τ, fun u i => hτ i u⟩⟩

section PairIndices

variable [Nontrivial T]

/-- Distinct factors provide independent inputs. -/
theorem same_factor {i k : I} (α β : MulAut T)
    (h : ∀ u : I → T, α (u i) = β (u k)) : i = k := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := exists_ne (1 : T)
  have he := h (Function.update 1 i x)
  rw [Function.update_self, Function.update_of_ne (Ne.symm hne), Pi.one_apply, map_one] at he
  exact hx (α.injective (he.trans (map_one α).symm))

theorem involutive : Function.Involutive C.p := by
  intro i
  apply same_factor (C.τ i * C.τ (C.p i)) (1 : MulAut T)
  intro u
  simpa only [C.eval, MulAut.mul_apply, MulAut.one_apply]
    using congrFun (A.J_involutive u) i

/-- Induced permutations of commuting automorphisms commute. -/
theorem perm_commute {α : MulAut (I → T)} (hc : Function.Commute α A.J)
    {s : Perm I} {θ : I → MulAut T} (he : ∀ u i, α u i = θ i (u (s i))) :
    Function.Commute C.p s := by
  intro i
  apply same_factor (θ i * C.τ (s i)) (C.τ i * θ (C.p i))
  intro u
  simpa only [he, C.eval, MulAut.mul_apply] using congrFun (hc u) i

include C in
/-- A constant alphabet would put a whole nontrivial factor in the kernel. -/
theorem active (i : I) : ∃ x, A.label x i ≠ 1 := by
  classical
  by_contra! h
  have hfix (u : I → T) : A.J u i = u i := by
    have h1 := h (A.σ u L.e)
    rw [A.label_apply, Pi.mul_apply, Pi.inv_apply, mul_inv_eq_one] at h1
    exact h1.symm
  have hp : C.p i = i :=
    same_factor (C.τ i) (1 : MulAut T) (fun u => (C.eval u i).symm.trans (hfix u))
  obtain ⟨a, ha⟩ := exists_ne (1 : T)
  let z : I → T := Pi.mulSingle i a
  have hz : z = 1 := by
    apply A.eq_one_of_fixed_conjugates
    intro v
    funext k
    by_cases hki : k = i
    · subst k
      exact hfix _
    have hpi : C.p k ≠ i := fun h => hki (C.p.injective (h.trans hp.symm))
    rw [C.eval]
    simp [z, Pi.mulSingle_eq_of_ne hpi, Pi.mulSingle_eq_of_ne hki]
  exact ha (by simpa [z] using congrFun hz i)

/-- Factor indices belonging to the same inversion orbit. -/
def orbitSetoid : Setoid I where
  r i k := i = k ∨ C.p i = k
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro i k (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (C.involutive _)
    · rintro i k l (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (C.involutive i).symm

abbrev Orbit := Quotient C.orbitSetoid

def orbit (i : I) : C.Orbit := Quotient.mk _ i

theorem orbit_eq (i k : I) : C.orbit i = C.orbit k ↔ i = k ∨ C.p i = k :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := C.orbitSetoid) h⟩

@[simp] theorem orbit_p (i : I) : C.orbit (C.p i) = C.orbit i :=
  ((C.orbit_eq i (C.p i)).mpr (Or.inr rfl)).symm

@[simp] theorem orbit_out (o : C.Orbit) : C.orbit o.out = o := Quotient.out_eq _

omit [Nontrivial T] in
/-- Letters on exchanged factors determine each other. -/
theorem paired_value (x : Q) (i : I) :
    C.τ i (A.label x (C.p i)) = (A.label x i)⁻¹ :=
  (C.eval _ _).symm.trans (congrFun (A.label_J x) i)

theorem paired_iff {i k : I} (hik : C.orbit i = C.orbit k) (x y : Q) :
    A.label x i = A.label y i ↔ A.label x k = A.label y k := by
  rcases (C.orbit_eq i k).mp hik with rfl | rfl
  · exact Iff.rfl
  symm
  rw [← (C.τ i).injective.eq_iff, C.paired_value, C.paired_value, inv_inj]

/-- The independent letters in one representative per orbit give a bijective
Cartesian chart. -/
noncomputable def chart : Q ≃ ∀ o : C.Orbit, A.alphabet o.out :=
  Equiv.ofBijective (fun x o => ⟨A.label x o.out, x, rfl⟩) (by
    constructor
    · intro x y h
      apply A.label_injective
      funext i
      apply (C.paired_iff (C.orbit_out (C.orbit i)) x y).mp
      exact congrArg Subtype.val (congrFun h (C.orbit i))
    · intro f
      have hl : ∀ o : C.Orbit, ∃ u, A.label (A.σ u L.e) o.out = (f o).val := by
        intro o
        obtain ⟨x, hx⟩ := (f o).property
        obtain ⟨u, rfl⟩ := A.transitive x
        exact ⟨u, hx⟩
      choose w hw using hl
      let u : I → T := fun i => w (C.orbit i) i
      refine ⟨A.σ u L.e, ?_⟩
      funext o
      apply Subtype.ext
      change A.label (A.σ u L.e) o.out = (f o).val
      rw [← hw o, A.label_apply, A.label_apply]
      simp only [Pi.mul_apply, Pi.inv_apply, C.eval, u, orbit_p, orbit_out])

theorem chart_iff (x y : Q) (i : I) :
    C.chart x (C.orbit i) = C.chart y (C.orbit i) ↔ A.label x i = A.label y i :=
  Subtype.ext_iff.trans (C.paired_iff (C.orbit_out (C.orbit i)) x y)

/-- Hamming adjacency in terms of the original factor indices. -/
theorem near_iff (x y : Q) :
    Cartesian.Near C.chart x y ↔ ∀ i k, A.label x i ≠ A.label y i →
      A.label x k ≠ A.label y k → i = k ∨ C.p i = k := by
  constructor
  · intro h i k hi hk
    exact (C.orbit_eq _ _).mp (h _ _ (mt (C.chart_iff x y i).mp hi) (mt (C.chart_iff x y k).mp hk))
  · intro h o o' ho ho'
    have h1 : A.label x o.out ≠ A.label y o.out := fun he => ho (Subtype.ext he)
    have h2 : A.label x o'.out ≠ A.label y o'.out := fun he => ho' (Subtype.ext he)
    simpa only [C.orbit_out] using (C.orbit_eq _ _).mpr (h _ _ h1 h2)

end PairIndices

variable [Finite I] [IsSimpleGroup T]

/-- Every member of the multiplication group permutes inversion orbits and
acts independently on the letters. -/
theorem coordinate_action (hna : ¬ IsMulCommutative T) (g : Perm Q) (hg : g ∈ L.mlt) :
    ∃ (u : I → T) (s : Perm I) (θ : I → MulAut T),
      Function.Commute C.p s ∧ ∀ x i,
        A.label (g x) i = u i * θ i (A.label x (s i)) * (A.J u i)⁻¹ := by
  obtain ⟨u, α, hc, hα⟩ := A.label_action g hg
  obtain ⟨s, hs⟩ := simple_permutesFactors hna α
  choose θ hθ using hs
  refine ⟨u, s, θ, C.perm_commute hc (θ := θ) (fun v i => hθ i v), ?_⟩
  intro x i
  rw [hα, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, hθ]

theorem near_invariant (hna : ¬ IsMulCommutative T) : L.Invariant (Cartesian.Near C.chart) := by
  intro g hg x y h
  obtain ⟨u, s, θ, hc, hθ⟩ := C.coordinate_action hna g hg
  rw [C.near_iff] at h ⊢
  intro i k hi hk
  have transfer (j : I) (h : A.label (g x) j ≠ A.label (g y) j) :
      A.label x (s j) ≠ A.label y (s j) := by
    intro he
    exact h (by rw [hθ, hθ, he])
  rcases h _ _ (transfer i hi) (transfer k hk) with e | e
  · exact Or.inl (s.injective e)
  · exact Or.inr (s.injective ((hc i).symm.trans e))

/-- The simple-loop Cartesian obstruction eliminates all but one orbit,
including when the original direct power has unequal orbit sizes. -/
theorem one_orbit [Finite T] (hna : ¬ IsMulCommutative T) (i k : I) :
    i = k ∨ C.p i = k := by
  rcases subsingleton_or_nontrivial C.Orbit with h | h
  · exact (C.orbit_eq i k).mp (Subsingleton.elim _ _)
  · exact (L.not_simple_of_invariant_near C.chart
      (fun o => A.three_letters hna o.out (C.active o.out))
      (C.near_invariant hna) A.simple).elim

end Pairing
end Palomar.Diagonal
