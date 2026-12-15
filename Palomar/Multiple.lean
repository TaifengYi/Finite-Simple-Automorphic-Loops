module

public import Palomar.Hom
public import Palomar.MultipleClass

/-!
# Projection onto one component

Lemma 6, from the identity orbit in a product to the corresponding orbit in
one component. The projection and a section both preserve the loop law.
A singleton factor need not be discarded.
-/

@[expose] public section

namespace Palomar.Loop
open Equiv Cartesian Multiple

variable {Q I : Type*} {K : I → Type*} [∀ i, Group (K i)]
variable {L : Loop Q} {j₀ : MulAut (∀ i, K i)} {d : Q → MulAut (∀ i, K i)}
variable {j : ∀ i, MulAut (K i)}
variable {e : Q ≃ ∀ i, innerClass (j i)}

namespace OrbitData

theorem coordinatewise [Finite I] (h : L.OrbitData j₀ d (PermutesFactors K))
    (hd : ∀ x t i, d x t i = (e x i).val (t i))
    (hsize : ∀ i, Nontrivial (innerClass (j i)) → 2 < Nat.card (innerClass (j i))) :
    ∀ g ∈ L.mlt, Coordinatewise e g := by
  apply L.coordinatewise_of_invariant_near e hsize
  apply L.invariant_near_of_cartesian
  apply L.permutes_mlt
  · intro x
    obtain ⟨a, ha, hx⟩ := h.left x
    exact permutes hd hx ha
  · intro x
    obtain ⟨a, ha, hx⟩ := h.right x
    exact permutes hd hx ha

/-- All hypotheses for descent to a simple quotient pass to a factor. -/
theorem on_coordinate (h : L.OrbitData j₀ d (PermutesFactors K))
    (hj : ∀ t i, j₀ t i = j i (t i))
    (hd : ∀ x t i, d x t i = (e x i).val (t i))
    (hc : ∀ g ∈ L.mlt, Coordinatewise e g) (i : I) :
    (L.coordinateLoop e hc i).OrbitData (j i) Subtype.val (fun _ => True) := by
  classical
  have hπ : L.Hom (L.coordinateLoop e hc i) (fun x => e x i) := L.coord_mul e hc i
  refine ⟨automorphic_of_surjective h.automorphic _ (L.coord_surjective e i) hπ,
    Subtype.val_injective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext a
    exact ⟨by rintro ⟨u, rfl⟩; exact u.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  · ext z
    have he := hd L.e (Function.update 1 i z) i
    rw [h.base, hj, Function.update_self] at he
    exact he.symm
  · intro x y hxy
    have hxy' : L.mul (L.coordLift e i x) (L.coordLift e i y) = L.e := by
      rw [← L.coordLift_mul e hc, hxy, coordinateLoop_e, coordLift_e]
    simpa only [coordLift_apply] using
      conjugate_coord hd (h.inverse _ _ hxy') (j i) (fun t => hj t i)
  · intro x
    obtain ⟨a, ha, hx⟩ := h.left (L.coordLift e i x)
    obtain ⟨p, hp⟩ := conjugator hd hx L ha (hc _ (L.left_mem (L.coordLift e i x))) i
    refine ⟨p, trivial, fun y => ?_⟩
    simpa only [left_apply, L.coord_mul e hc, coordLift_apply] using hp (L.coordLift e i y)
  · intro x
    obtain ⟨a, ha, hx⟩ := h.right (L.coordLift e i x)
    obtain ⟨p, hp⟩ := conjugator hd hx L ha (hc _ (L.right_mem (L.coordLift e i x))) i
    refine ⟨p, trivial, fun y => ?_⟩
    simpa only [right_apply, L.coord_mul e hc, coordLift_apply] using hp (L.coordLift e i y)
  · intro k
    let u : ∀ i, K i := Function.update 1 i k
    obtain ⟨g, hg, hact⟩ := h.inner u
    have hfactor (j : I) (t : ∀ i, K i) :
        (MulAut.conj u) t j = (MulAut.conj (u j)) (t j) := rfl
    have hgc : Coordinatewise e g :=
      fun j => coord_iff hd hact (MulAut.conj (u j)) (hfactor j)
    refine ⟨L.coordPerm e i g hgc,
      hg.of_surjective hπ (L.coord_surjective e i)
        (fun x => (L.coordPerm_apply e i g hgc x).symm), ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := L.coord_surjective e i x
    rw [coordPerm_apply]
    simpa only [u, Function.update_self] using
      conjugate_coord hd (hact y) (MulAut.conj (u i)) (hfactor i)

/-- A stronger conclusion than existence of a factor loop. The projection
preserves multiplication and has a multiplicative section. -/
theorem project_with_section [Finite I] (h : L.OrbitData j₀ d (PermutesFactors K))
    (j : ∀ i, MulAut (K i)) (hj : ∀ t i, j₀ t i = j i (t i))
    (hsize : ∀ i, Nontrivial (innerClass (j i)) → 2 < Nat.card (innerClass (j i)))
    (i : I) :
    ∃ (M : Loop (innerClass (j i))) (π : Q → innerClass (j i)) (s : innerClass (j i) → Q),
      M.OrbitData (j i) Subtype.val (fun _ => True) ∧ L.Hom M π ∧ M.Hom L s ∧
      Function.RightInverse s π := by
  obtain ⟨e, hd⟩ := exists_chart j hj h.injective h.range_eq
  have hc := h.coordinatewise hd hsize
  exact ⟨L.coordinateLoop e hc i, (fun x => e x i), L.coordLift e i,
    h.on_coordinate hj hd hc i, L.coord_mul e hc i, L.coordLift_mul e hc i,
    L.coordLift_apply e i⟩

/-- Lemma 6. The several-component case reduces to the one-component case
and cannot increase the order. -/
theorem project [Finite I] [Finite Q] (h : L.OrbitData j₀ d (PermutesFactors K))
    (j : ∀ i, MulAut (K i)) (hj : ∀ t i, j₀ t i = j i (t i))
    (hsize : ∀ i, Nontrivial (innerClass (j i)) → 2 < Nat.card (innerClass (j i)))
    (i : I) :
    ∃ M : Loop (innerClass (j i)), M.OrbitData (j i) Subtype.val (fun _ => True) ∧
      Nat.card (innerClass (j i)) ≤ Nat.card Q := by
  obtain ⟨M, π, s, hM, _, _, hs⟩ := h.project_with_section j hj hsize i
  exact ⟨M, hM, Nat.card_le_card_of_surjective π hs.surjective⟩

end OrbitData
end Palomar.Loop
