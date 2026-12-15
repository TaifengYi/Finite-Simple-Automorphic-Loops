module

public import Palomar.DiagonalOrbit
public import Palomar.DiagonalSigned
import Mathlib.Tactic.Group

/-!
# Primitive reduction for a nonabelian simple power

The factor orbits of the loop inversion have already been reduced to one by
the Cartesian argument. If more than one factor remains, inversion exchanges
two factors. Projection to the first letter identifies the loop with the
diagonal model. The signed affine argument then gives associativity.
-/

@[expose] public section

namespace Palomar

open Equiv Subgroup

variable {Q I T : Type*} [Group T] [Finite T] [IsSimpleGroup T] [Finite I]

namespace Diagonal.Pairing

variable {L : Loop Q} {ha : L.Automorphic} {A : Action L ha (I → T)}
    (C : Pairing A) (hna : ¬ IsMulCommutative T) (i : I)

/-- When the two factors are exchanged, the first letter runs through the
whole group and determines the point. -/
noncomputable def diagonalChart (hi : C.p i ≠ i) (hn : ¬ IsMulCommutative T) : Q ≃ T :=
  Equiv.ofBijective (fun x => A.label x i) (by
    constructor
    · intro x y h
      apply A.label_injective
      funext k
      exact (C.paired_iff ((C.orbit_eq i k).mpr (C.one_orbit hn i k)) x y).mp h
    · intro a
      classical
      refine ⟨A.σ (Pi.mulSingle i a) L.e, ?_⟩
      simp [A.label_apply, C.eval, Pi.mulSingle_eq_of_ne hi])

include C hna in
/-- Equation (3) in a possibly twisted choice of the two direct factors. -/
theorem signed_action (g : Perm Q) (hg : g ∈ L.mlt) :
    ∃ ψ : MulAut T,
      (∀ x, A.label (g x) i = A.label (g L.e) i * ψ (A.label x i)) ∨
      (∀ x, A.label (g x) i = A.label (g L.e) i * ψ ((A.label x i)⁻¹)) := by
  obtain ⟨u, s, θ, _, hθ⟩ := C.coordinate_action hna g hg
  let ψ := MulAut.conj (A.J u i) * θ i
  have hf (x : Q) : A.label (g x) i = A.label (g L.e) i * ψ (A.label x (s i)) := by
    rw [hθ, hθ, A.label_e, Pi.one_apply, map_one]
    simp only [ψ, MulAut.mul_apply, MulAut.conj_apply]
    group
  rcases C.one_orbit hna i (s i) with hs | hs
  · exact ⟨ψ, Or.inl fun x => by rw [hf, ← hs]⟩
  · refine ⟨ψ * (C.τ i)⁻¹, Or.inr fun x => ?_⟩
    rw [hf, ← hs, ← C.paired_value]
    simp only [MulAut.mul_apply, MulAut.inv_apply_self]

omit [Finite T] [IsSimpleGroup T] [Finite I] in
/-- All group conjugations are obtained from the identity stabilizer. -/
theorem conjugations (hi : C.p i ≠ i) (t : T) :
    ∃ g ∈ L.mlt, g L.e = L.e ∧ ∀ x, A.label (g x) i = t * A.label x i * t⁻¹ := by
  classical
  let v : I → T := Pi.mulSingle i t
  let u := v * A.J v
  have hv : v i = t := by simp [v]
  have hv' : A.J v i = 1 := by
    rw [C.eval]
    simp [v, Pi.mulSingle_eq_of_ne hi]
  have hu : u i = t := by simp only [u, Pi.mul_apply, hv, hv', mul_one]
  have hu' : A.J u i = t := by
    rw [show u = v * A.J v from rfl, map_mul, A.J_involutive, Pi.mul_apply, hv, hv', one_mul]
  have hf (x : Q) : A.label (A.σ u x) i = t * A.label x i * t⁻¹ := by
    rw [A.label_translate, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, hu, hu']
  refine ⟨_, A.mem u, (A.J_fix u).mpr ?_, hf⟩
  funext k
  by_cases h : k = i
  · rw [h, hu, hu']
  have hnk : v k = 1 := by simp [v, Pi.mulSingle_eq_of_ne h]
  simp only [u, map_mul, A.J_involutive v, Pi.mul_apply, hnk, one_mul, mul_one]

include hna in
/-- The two-factor diagonal case, with no prior choice of diagonal twisting. -/
theorem associative (hi : C.p i ≠ i) : L.Associative := by
  let e := (C.diagonalChart i hi hna).symm
  let f := fun x y => e.symm (L.mul (e x) (e y))
  have he : e 1 = L.e := e.eq_symm_apply.mp
    (show 1 = A.label L.e i by simp)
  have heq (x : Q) : e.symm x = A.label x i := rfl
  have hconj : Equivariant f := by
    intro t x y
    obtain ⟨g, hg, hge, hact⟩ := C.conjugations i hi t
    have hg' (a : T) : e (t * a * t⁻¹) = g (e a) := by
      apply e.symm.injective
      rw [e.symm_apply_apply, heq, hact, ← heq, e.symm_apply_apply]
    unfold f
    rw [hg', hg', ← ha g hg hge, heq, heq, hact]
  have h1 (x : T) : f 1 x = x := by simp [f, he]
  have hm (x : T) : f x 1 = x := by simp [f, he]
  have hinv (x : T) : f x x⁻¹ = 1 := by
    have hix : L.inv (e x) = e x⁻¹ := by
      apply e.symm.injective
      rw [e.symm_apply_apply, heq, A.label_inv, Pi.inv_apply, ← heq, e.symm_apply_apply]
    unfold f
    rw [← hix, L.mul_inv, heq, A.label_e, Pi.one_apply]
  have signed (g : Perm Q) (hg : g ∈ L.mlt) (x : T) (hx : g L.e = e x) :
      SignedAffine x (fun y => e.symm (g (e y))) := by
    obtain ⟨ψ, hψ⟩ := C.signed_action hna i g hg
    refine ⟨ψ, ?_⟩
    rcases hψ with h | h
    · exact Or.inl fun y => by
        simpa only [hx, ← heq, e.symm_apply_apply] using h (e y)
    · exact Or.inr fun y => by
        simpa only [hx, ← heq, e.symm_apply_apply] using h (e y)
  apply associative_of_products L e
  exact signed_products hna f hconj h1 hm hinv
    (fun x => signed (L.left (e x)) (L.left_mem _) x (L.mul_one _))
    (fun x => signed (L.right (e x)) (L.right_mem _) x (L.one_mul _))

end Diagonal.Pairing

namespace Loop

variable (L : Loop Q) (ha : L.Automorphic) (hs : L.Simple) (hj : L.inversion ha ≠ 1)
    (hna : ¬ IsMulCommutative T) (σ : (I → T) →* Perm Q) (hi : Function.Injective σ)
    (hm : ∀ u, σ u ∈ L.mlt) (ht : ∀ q, ∃ u, σ u L.e = q)
    (hg : L.mlt ≤ normalizer σ.range) (hjg : L.inversion ha ∈ normalizer σ.range)

include ha hs hj hna hi hm ht hg hjg

/-- A transitive normal nonabelian simple power normalized by nonidentity loop
inversion has at most one factor unless the loop is associative. -/
theorem power_reduction : Subsingleton I ∨ L.Associative := by
  let A : Diagonal.Action L ha (I → T) := ⟨hs, hj, σ, hi, hm, ht, hg, hjg⟩
  obtain ⟨C⟩ := Diagonal.Pairing.exists_pairing A hna
  rcases subsingleton_or_nontrivial I with h | h
  · exact Or.inl h
  obtain ⟨i, k, hik⟩ := exists_pair_ne I
  have hki := (C.one_orbit hna i k).resolve_left hik
  exact Or.inr (C.associative hna i (hki ▸ hik.symm))

/-- In the nonassociative case the normal subgroup itself is nonabelian simple. -/
theorem power_simple_or_associative :
    (IsSimpleGroup σ.range ∧ ¬ IsMulCommutative σ.range) ∨ L.Associative := by
  rcases L.power_reduction ha hs hj hna σ hi hm ht hg hjg with h | h
  · left
    have hne : Nonempty I := by
      by_contra hempty
      apply hj
      ext x
      obtain ⟨u, rfl⟩ := ht x
      have h1 : u = 1 := funext fun i => (hempty ⟨i⟩).elim
      simp [h1]
    obtain ⟨i⟩ := hne
    let e : T ≃* (I → T) :=
      { toFun := fun a _ => a
        invFun := fun u => u i
        left_inv := fun _ => rfl
        right_inv := fun u => funext fun k => congrArg u (Subsingleton.elim i k)
        map_mul' := fun _ _ => rfl }
    let f := e.trans (MonoidHom.ofInjective hi)
    refine ⟨f.symm.isSimpleGroup, fun hc => hna ⟨⟨fun a b => f.injective ?_⟩⟩⟩
    rw [map_mul, map_mul, mul_comm']
  · exact Or.inr h

end Loop
end Palomar
