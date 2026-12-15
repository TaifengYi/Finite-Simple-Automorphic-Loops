module

public import Palomar.CharacterCriterion

/-!
# Integrality at an individual suborbit

If a suborbit has size `k`, and `χ` of degree `d` is a permutation
constituent, then `k χ(Lₓ) / d` is an algebraic integer for every point
of that suborbit. The proof realizes the orbital adjacency operator as a
sum in the integral group ring. It also applies to nonautomorphic loops.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V : Type*} {L : Loop Q}

/-- A suborbit relative to the identity point. -/
noncomputable abbrev suborbit (L : Loop Q) (x : Q) := MulAction.orbit (stab L) x

/-- The size of a suborbit. -/
noncomputable def subdegree (L : Loop Q) (x : Q) := Nat.card (suborbit L x)

private noncomputable def orbitPerm (x : Q) (k : stab L) : Equiv.Perm (suborbit L x) :=
  k.val.val.subtypePerm fun z => by
    change k • z ∈ MulAction.orbit (stab L) x ↔ z ∈ MulAction.orbit (stab L) x
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]

variable [Fintype Q]

/-- The orbit sum of translations is in the permutation commutant.
At a test point `y`, reindex the suborbit by `R_{g y}⁻¹ g Rᵧ`. -/
theorem suborbit_commutes (x : Q) [Fintype (suborbit L x)] (g : L.mlt) :
    action L g * (∑ z : suborbit L x, action L (lx L z.val)) =
      (∑ z : suborbit L x, action L (lx L z.val)) * action L g := by
  classical
  apply onPoints_ext
  intro y
  let k := (rx L (g.val y))⁻¹ * g * rx L y
  have hk : k ∈ stab L := by
    change k.val L.e = L.e
    simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, rx_apply,
      L.one_mul, Equiv.Perm.inv_eq_iff_eq]
  rw [Finset.mul_sum, Finset.sum_mul, LinearMap.sum_apply, LinearMap.sum_apply]
  apply Fintype.sum_equiv (orbitPerm x ⟨k, hk⟩)
  intro z
  simp only [mul_apply_eq_comp, action, permRep_single, Subgroup.coe_subtype]
  have he : g.val (L.mul z.val y) = L.mul (k.val z.val) (g.val y) := by
    change g.val (L.mul z.val y) = (rx L (g.val y)).val (k.val z.val)
    simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply, rx_apply]
  exact congrArg (fun a : Q => (Pi.single a 1 : Q → ℂ)) he

variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ L.mlt V} [ρ.IsIrreducible]

/-- The eigenvalue of the suborbit adjacency operator. -/
theorem suborbit_scalar (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (x : Q) [Fintype (suborbit L x)] :
    ∑ z : suborbit L x, ρ (lx L z.val) =
      ((subdegree L x : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V)) •
        (1 : Module.End ℂ V) := by
  let S : Module.End ℂ V := ∑ z : suborbit L x, ρ (lx L z.val)
  have hS (g : L.mlt) : S ∘ₗ ρ g = ρ g ∘ₗ S := by
    apply LinearMap.ext
    intro v
    apply hf
    have he := DFunLike.congr_fun (suborbit_commutes x g).symm (f v)
    simpa only [S, LinearMap.comp_apply, mul_apply_eq_comp, LinearMap.sum_apply,
      map_sum, f.isIntertwining] using he
  let T : ρ.IntertwiningMap ρ := ⟨S, hS⟩
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
  have ht : c • (1 : Module.End ℂ V) = S :=
    congrArg (fun t : ρ.IntertwiningMap ρ => t.toLinearMap) hc
  have he (z : suborbit L x) : ρ.character (lx L z.val) = ρ.character (lx L x) := by
    obtain ⟨h, hh⟩ := z.property
    have heq : h.val.val x = z.val := hh
    have hfix : h.val.val L.e = L.e := h.property
    simpa only [hfix, heq, lx_e, inv_one, mul_one] using
      displacement_invariant f hf h.val.property L.e x
  have htrace : c * (Module.finrank ℂ V : ℂ) = subdegree L x * ρ.character (lx L x) := by
    have h := congrArg (LinearMap.trace ℂ V) ht
    rw [map_smul, smul_eq_mul, show LinearMap.trace ℂ V 1 = (Module.finrank ℂ V : ℂ)
      from by rw [← map_one ρ]; exact char_one ρ] at h
    rw [h, subdegree]
    unfold S
    rw [map_sum]
    change ∑ z : suborbit L x, ρ.character (lx L z.val) = _
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [← mul_div_assoc, ← htrace, mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr (degree_pos L ρ).ne')]
  exact ht.symm

/-- The suborbit eigenvalue is integral over the integers. -/
theorem suborbit_integral (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) (x : Q) :
    IsIntegral ℤ ((subdegree L x : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V)) := by
  classical
  have : Nontrivial V := Module.finrank_pos_iff.mp (degree_pos L ρ)
  let A := ∑ z : suborbit L x, MonoidAlgebra.of ℤ L.mlt (lx L z.val)
  have h := (IsIntegral.of_finite ℤ A).map (MonoidAlgebra.lift ℤ (Module.End ℂ V) L.mlt ρ)
  rw [← isIntegral_algebraMap_iff (B := Module.End ℂ V), Algebra.algebraMap_eq_smul_one,
    ← suborbit_scalar f hf x]
  simpa only [A, map_sum, MonoidAlgebra.lift_of] using h

end Palomar.Character
