module

public import Palomar.CharacterBound
public import Mathlib.GroupTheory.Index

/-!
# Irreducible characters and class sums

A conjugacy-class sum acts on a complex irreducible by the scalar obtained
by taking traces. The expansion of the regular character isolates the identity.
-/

@[expose] public section

namespace Palomar.Character

open Representation

universe u
variable {G : Type u} [Group G] {χ : G → ℂ}

theorem degree_ne_zero (hχ : Irreducible χ) : χ 1 ≠ 0 := by
  obtain ⟨V, _, _, _, ρ, hirr, rfl⟩ := hχ
  have h : Nontrivial V := by
    by_contra! hs
    have : Subsingleton (Submodule ℂ V) := (Submodule.subsingleton_iff _).mpr hs
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.ext (Subsingleton.elim _ _))
  rw [char_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'

theorem char_of_isConj (hχ : Irreducible χ) {x y : G} (h : IsConj x y) :
    χ y = χ x := by
  obtain ⟨_, _, _, _, ρ, _, rfl⟩ := hχ
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact char_conj ρ x g

private def classPerm (d g : G) : Equiv.Perm (conjugatesOf d) :=
  Equiv.Perm.subtypePerm (MulAut.conj g).toEquiv (fun x => by
    have h : IsConj x ((MulAut.conj g) x) := isConj_iff.mpr ⟨g, rfl⟩
    exact ⟨fun hd => IsConj.trans hd h.symm, fun hd => IsConj.trans hd h⟩)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sum over a conjugacy class acts by a scalar. -/
theorem scalar_class_sum (ρ : Representation ℂ G V) [FiniteDimensional ℂ V]
    [ρ.IsIrreducible] (d : G) [Fintype (conjugatesOf d)] :
    ∃ c : ℂ, c • (1 : Module.End ℂ V) = ∑ x : conjugatesOf d, ρ x.val := by
  let S : Module.End ℂ V := ∑ x : conjugatesOf d, ρ x.val
  have hS (g : G) : S ∘ₗ ρ g = (ρ g) ∘ₗ S := by
    change S * ρ g = ρ g * S
    unfold S
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (classPerm d g)
    intro x
    rw [← map_mul, ← map_mul]
    change ρ (g * x.val) = ρ (g * x.val * g⁻¹ * g)
    rw [mul_assoc, inv_mul_cancel, mul_one]
  let T : ρ.IntertwiningMap ρ := ⟨S, hS⟩
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
  exact ⟨c, congrArg (fun t : ρ.IntertwiningMap ρ => t.toLinearMap) hc⟩

/-- The character is a simultaneous eigenfunction for the class sums. -/
theorem sum_conjugates_mul (hχ : Irreducible χ) (d g : G) [Fintype (conjugatesOf d)] :
    ∑ x : conjugatesOf d, χ (x.val * g) =
      ((Nat.card (conjugatesOf d) : ℂ) * χ d / χ 1) * χ g := by
  have hne := degree_ne_zero hχ
  have hval (x : conjugatesOf d) : χ x.val = χ d := char_of_isConj hχ x.property
  obtain ⟨_, _, _, _, ρ, _, rfl⟩ := hχ
  obtain ⟨c, hc⟩ := scalar_class_sum ρ d
  have h (a : G) : ∑ x : conjugatesOf d, ρ.character (x.val * a) = c * ρ.character a := by
    simp only [Representation.character, map_mul]
    rw [← map_sum, ← Finset.sum_mul, ← hc, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  have he : c = (Nat.card (conjugatesOf d) : ℂ) * ρ.character d / ρ.character 1 := by
    rw [eq_div_iff hne, ← h, Nat.card_eq_fintype_card]
    simp only [mul_one, hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (h g).trans (congrArg (· * ρ.character g) he)

variable [Finite G]

/-- Class size in terms of the centralizer. -/
theorem class_card (d : G) : (Nat.card (conjugatesOf d) : ℂ) =
    (Nat.card G : ℂ) / Nat.card (Subgroup.centralizer {d}) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ← Nat.cast_mul,
    Nat.card_coe_set_eq, ← Subgroup.index_centralizer_eq_ncard, Subgroup.index_mul_card]

/-- The trace of the regular action vanishes away from the identity. -/
theorem regular_char [DecidableEq G] (g : G) :
    (permRep (MulAction.toPermHom G G) ℂ).character g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  rw [permRep_character]
  change (Nat.card {x : G // g * x = x} : ℂ) = _
  by_cases hg : g = 1
  · subst g; simp
  have he (x : G) : g * x ≠ x := fun h => hg (mul_right_cancel (h.trans (one_mul x).symm))
  let _ : IsEmpty {x : G // g * x = x} := ⟨fun x => he x.val x.property⟩
  simp [hg]

/-- The multiplicity of each irreducible in the regular action equals its degree. -/
theorem regular_coeff [Fintype G] (χ : G → ℂ) :
    coeff χ (permRep (MulAction.toPermHom G G) ℂ).character = χ 1 := by
  classical
  rw [coeff_apply, Fintype.sum_eq_single 1]
  · rw [regular_char, ite_eq_left rfl, inv_one, inv_mul_cancel_left₀]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  · intro x hx
    simp [regular_char, hx]

/-- The regular character as a weighted sum of all irreducible characters. -/
theorem delta [DecidableEq G] (x : G) :
    (if x = 1 then (Nat.card G : ℂ) else 0) =
      ∑ χ ∈ irreducibles G, χ 1 * χ x := by
  let _ := Fintype.ofFinite G
  rw [← regular_char, expansion]
  simp only [regular_coeff]

end Palomar.Character
