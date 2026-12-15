module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Expansion of a complex representation character

Work with a finite set of functions, so duplicate copies of equivalent
representations do not produce multiple entries of the character table.
Schur orthogonality gives finiteness. Maschke's theorem and induction on
dimension give the expansion formula.
-/

@[expose] public section

noncomputable section
namespace Palomar.Character

open Representation

universe u

variable {G : Type u} [Group G] {χ ψ : G → ℂ}

/-- The irreducible complex characters of a group. -/
def Irreducible (χ : G → ℂ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ χ = ρ.character

section Coefficients
variable [Fintype G]

/-- The coefficient of the irreducible character `χ` in a class function. -/
def coeff (χ : G → ℂ) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := (Nat.card G : ℂ)⁻¹ * ∑ g : G, φ g * χ g⁻¹
  map_add' φ ψ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c φ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm]

theorem coeff_apply (χ ψ : G → ℂ) :
    coeff χ ψ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, ψ g * χ g⁻¹ := rfl

theorem coeff_self (hχ : Irreducible χ) : coeff χ χ = 1 := by
  obtain ⟨_, _, _, _, ρ, _, rfl⟩ := hχ
  simpa only [coeff_apply, ite_eq_left (show Nonempty (ρ.Equiv ρ) from ⟨.refl ρ⟩), Nat.cast_one] using
    char_orthonormal ρ ρ

theorem coeff_zero (hχ : Irreducible χ) (hψ : Irreducible ψ) (hne : χ ≠ ψ) :
    coeff χ ψ = 0 := by
  obtain ⟨_, _, _, _, ρ, _, rfl⟩ := hχ
  obtain ⟨_, _, _, _, σ, _, rfl⟩ := hψ
  have h : ¬Nonempty (ρ.Equiv σ) := fun ⟨e⟩ => hne (char_iso e)
  simpa only [coeff_apply, ite_eq_right h, Nat.cast_zero] using char_orthonormal σ ρ

theorem irreducible_linearIndependent :
    LinearIndependent ℂ (fun χ : {χ : G → ℂ // Irreducible χ} => χ.val) := by
  rw [linearIndependent_iff']
  intro s c he i hi
  have h := congrArg (coeff i.val) he
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at h
  · simpa only [map_smul, coeff_self i.property, smul_eq_mul, mul_one] using h
  · intro j _ hji
    rw [map_smul, coeff_zero i.property j.property (fun h => hji (Subtype.ext h.symm)), smul_zero]

end Coefficients

theorem irreducible_finite (G : Type u) [Group G] [Finite G] :
    {χ : G → ℂ | Irreducible χ}.Finite := by
  let _ := Fintype.ofFinite G
  exact (irreducible_linearIndependent (G := G)).finite

/-- The finite set of distinct irreducible characters. -/
def irreducibles (G : Type u) [Group G] [Finite G] : Finset (G → ℂ) :=
  (irreducible_finite G).toFinset

@[simp] theorem mem_irreducibles [Finite G] :
    χ ∈ irreducibles G ↔ Irreducible χ := by
  simp [irreducibles]

variable {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem split_of_reducible [Finite G] [Nontrivial V] (ρ : Representation ℂ G V)
    (hρ : ¬ ρ.IsIrreducible) :
    ∃ P Q : Subrepresentation ρ, IsCompl P.toSubmodule Q.toSubmodule ∧
      P.toSubmodule ≠ ⊤ ∧ Q.toSubmodule ≠ ⊤ := by
  have hn : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  have h : ¬ ∀ P : Subrepresentation ρ, P = ⊥ ∨ P = ⊤ :=
    fun hall => hρ ((isSimpleOrder_iff _).mpr ⟨hn, hall⟩)
  push Not at h
  obtain ⟨P, hPb, hPt⟩ := h
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  have hQt : Q ≠ ⊤ := by
    intro hQ
    apply hPb
    simpa [hQ] using hPQ.disjoint.eq_bot
  exact ⟨P, Q,
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hPQ.disjoint.eq_bot),
     codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hPQ.codisjoint.eq_top)⟩,
    fun z => hPt (Subrepresentation.ext z), fun z => hQt (Subrepresentation.ext z)⟩

theorem char_split (ρ : Representation ℂ G V) (P Q : Subrepresentation ρ)
    (hc : IsCompl P.toSubmodule Q.toSubmodule) :
    ρ.character = P.toRepresentation.character + Q.toRepresentation.character := by
  funext g
  have hp : P.toSubmodule ∈ Module.End.invtSubmodule (ρ g) := P.apply_mem_toSubmodule g
  have hq : Q.toSubmodule ∈ Module.End.invtSubmodule (ρ g) := Q.apply_mem_toSubmodule g
  rw [Representation.character, ← LinearMap.trace_conj' (ρ g)
    (P.toSubmodule.prodEquivOfIsCompl Q.toSubmodule hc).symm,
    Submodule.conj_symm_prodEquivOfIsCompl_eq_prodMap_restrict hc hp hq,
    LinearMap.trace_prodMap']
  rfl

variable [Fintype G]

/-- Decomposition into distinct irreducible characters with coefficients
given by Schur inner products. -/
theorem expansion (ρ : Representation ℂ G V) (g : G) :
    ρ.character g = ∑ χ ∈ irreducibles G, coeff χ ρ.character * χ g := by
  classical
  induction hdim : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases subsingleton_or_nontrivial V with hs | hn
    · have hzero : ρ.character = 0 := by
        funext x
        rw [Representation.character, Subsingleton.elim (ρ x) 0, map_zero]
        rfl
      simp [hzero]
    by_cases hirr : ρ.IsIrreducible
    · have hχ : Irreducible ρ.character := ⟨V, inferInstance, inferInstance, inferInstance, ρ, hirr, rfl⟩
      rw [Finset.sum_eq_single_of_mem ρ.character (mem_irreducibles.mpr hχ)]
      · rw [coeff_self hχ, one_mul]
      · intro ψ hψ hne
        rw [coeff_zero (mem_irreducibles.mp hψ) hχ hne, zero_mul]
    obtain ⟨P, Q, hc, hp, hq⟩ := split_of_reducible ρ hirr
    have hP := ih _ ((Submodule.finrank_lt hp).trans_eq hdim) P.toRepresentation rfl
    have hQ := ih _ ((Submodule.finrank_lt hq).trans_eq hdim) Q.toRepresentation rfl
    rw [char_split ρ P Q hc, Pi.add_apply, hP, hQ]
    simp only [map_add, add_mul, Finset.sum_add_distrib]

end Palomar.Character
end
