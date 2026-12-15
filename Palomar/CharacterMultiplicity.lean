module

public import Palomar.CharacterAction
public import Mathlib.RepresentationTheory.Maschke

/-!
# Multiplicity one for actions containing loop translations

The permutation commutant is commutative. A retraction supplied by Maschke
then embeds each multiplicity space in the endomorphism ring of the
irreducible in question. Schur's lemma gives the bound.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {G k V W Q : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- An injected subrepresentation splits whenever the group order is
invertible. -/
theorem intertwiner_retraction [NeZero (Nat.card G : k)] (f : σ.IntertwiningMap ρ)
    (hf : Function.Injective f) : ∃ r : ρ.IntertwiningMap σ, ∀ w, r (f w) = w := by
  let F := IntertwiningMap.equivLinearMapAsModule σ ρ f
  have hi : Function.Injective F := fun _ _ he => hf he
  obtain ⟨R, hR⟩ := MonoidAlgebra.exists_leftInverse_of_injective F
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule ρ σ).symm R, fun w => ?_⟩
  exact DFunLike.congr_fun hR (σ.asModuleEquiv.symm w)

/-- Commutativity of the commutant implies multiplicity at most one. -/
theorem multiplicity_of_commutative [NeZero (Nat.card G : k)] [IsAlgClosed k]
    (hc : ∀ a b : ρ.IntertwiningMap ρ, a.comp b = b.comp a)
    (σ : Representation k G W) [FiniteDimensional k W] [σ.IsIrreducible] :
    Module.finrank k (σ.IntertwiningMap ρ) ≤ 1 := by
  rcases subsingleton_or_nontrivial (σ.IntertwiningMap ρ) with hs | hn
  · simp [Module.finrank_eq_zero_of_subsingleton]
  obtain ⟨f, hf⟩ := exists_ne (0 : σ.IntertwiningMap ρ)
  obtain ⟨r, hr⟩ := intertwiner_retraction f ((IsIrreducible.injective_or_eq_zero f).resolve_right hf)
  have recover (b : σ.IntertwiningMap ρ) (w : W) : f (r (b w)) = b w := by
    have h := congrArg (fun a : ρ.IntertwiningMap ρ => a (f w)) (hc (f.comp r) (b.comp r))
    simpa only [IntertwiningMap.comp_apply, hr] using h
  have hi : Function.Injective (IntertwiningMap.llcomp σ ρ σ r) := by
    intro b c he
    change r.comp b = r.comp c at he
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    change b w = c w
    rw [← recover b w, ← recover c w]
    exact congrArg (fun a : σ.IntertwiningMap σ => f (a w)) he
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq
    (IsIrreducible.finrank_intertwiningMap_self σ)

/-- Section 4.1. Every irreducible of the acting group occurs with multiplicity
at most one in the permutation representation. -/
theorem permRep_multiplicity_le_one [Finite Q] [NeZero (Nat.card G : k)] [IsAlgClosed k]
    (L : Loop Q) (p : G →* Equiv.Perm Q) (hp : L.mlt ≤ p.range)
    (σ : Representation k G W) [FiniteDimensional k W] [σ.IsIrreducible] :
    Module.finrank k (σ.IntertwiningMap (permRep p k)) ≤ 1 :=
  multiplicity_of_commutative (permRep_commutative p L hp) σ

end Palomar.Character
