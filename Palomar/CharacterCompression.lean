module

public import Palomar.CharacterProjection

/-!
# Traces of normalizing permutations on permutation summands

A normalizing involution need not preserve each irreducible summand.
Instead of choosing extensions, compress it to each summand. Commutativity
of the permutation commutant gives a polynomial identity on the compressed
operators. This suffices for integrality of their traces.
-/

@[expose] public section

namespace Palomar.Character

open Representation

/-- If `p` commutes with its conjugate by `u`, as well as with `u²`,
powers of `p*u` are periodic starting at the second power. -/
theorem compressed_period {M : Type*} [Monoid M] {p u v : M} (hp : p * p = p)
    (hvu : v * u = 1) (hc : Commute p (u * p * v)) (h₂ : Commute p (u ^ 2))
    {k : ℕ} (hu : u ^ k = 1) : (p * u) ^ (k + 2) = (p * u) ^ 2 := by
  have hs : (p * u) ^ 2 = (u * p) ^ 2 := by
    calc
      _ = p * (u * p * v) * u ^ 2 := by
        simp only [sq, mul_assoc, ← mul_assoc v u u, hvu, one_mul]
      _ = u * p * v * (u ^ 2 * p) := by rw [hc.eq, mul_assoc, h₂.eq]
      _ = (u * p) ^ 2 := by
        simp only [sq, mul_assoc, ← mul_assoc v u, hvu, one_mul]
  have hp' : (p * u) ^ 2 * p = (p * u) ^ 2 := by
    rw [hs]
    simp only [sq, mul_assoc, hp]
  have he (m : ℕ) : (p * u) ^ (m + 2) = (p * u) ^ 2 * u ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m.succ + 2 = (m + 2) + 1 from rfl, pow_succ', ih, ← mul_assoc,
        ← pow_succ', pow_succ (p * u) 2, ← mul_assoc _ p u, hp', mul_assoc, pow_succ' u m]
  rw [he, hu, mul_one]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem trace_periodic_mem {A : Module.End ℂ V} {k : ℕ} (ha : A ^ (k + 2) = A ^ 2)
    (S : AddSubmonoid ℂ) (hs : ∀ z, z ^ k = 1 → z ∈ S) : LinearMap.trace ℂ V A ∈ S := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply S.multiset_sum_mem
  intro z hz
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly A z).mpr
    (Polynomial.isRoot_of_mem_roots hz)).exists_hasEigenvector
  by_cases h : z = 0
  · rw [h]
    exact S.zero_mem
  apply hs
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [← pow_add, one_mul]
  apply smul_left_injective (R := ℂ) hv.2
  change z ^ (k + 2) • v = z ^ 2 • v
  rw [← hv.pow_apply, ← hv.pow_apply, ha]

theorem integral_trace_periodic {A : Module.End ℂ V} {k : ℕ} (hk : 0 < k)
    (ha : A ^ (k + 2) = A ^ 2) : IsIntegral ℤ (LinearMap.trace ℂ V A) := by
  rw [← mem_integralClosure_iff]
  apply trace_periodic_mem ha (integralClosure ℤ ℂ).toAddSubmonoid
  intro z hz
  exact IsIntegral.of_pow hk (by rw [hz]; exact isIntegral_one)

theorem integer_trace_periodic {A : Module.End ℂ V} (ha : A ^ (2 + 2) = A ^ 2) :
    ∃ t : ℤ, LinearMap.trace ℂ V A = t := by
  have hh : LinearMap.trace ℂ V A ∈ (algebraMap ℤ ℂ).range.toAddSubmonoid := by
    apply trace_periodic_mem ha
    intro z hz
    rcases sq_eq_one_iff.mp hz with he | he
    · exact ⟨1, (map_one _).trans he.symm⟩
    exact ⟨-1, (map_neg _ 1).trans ((congrArg Neg.neg (map_one _)).trans he.symm)⟩
  obtain ⟨t, ht⟩ := hh
  exact ⟨t, ht.symm⟩

variable {Q : Type*} {L : Loop Q}

/-- Ambient permutations act on the full function space. -/
noncomputable abbrev whole (Q : Type*) := permRep (MonoidHom.id (Equiv.Perm Q)) ℂ

theorem intertwiner_commutes (P : (action L).IntertwiningMap (action L))
    {g : Equiv.Perm Q} (hg : g ∈ L.mlt) : Commute P.toLinearMap (whole Q g) := by
  show P.toLinearMap * whole Q g = whole Q g * P.toLinearMap
  apply LinearMap.ext
  intro w
  exact IntertwiningMap.isIntertwining (action L) (action L) P ⟨g, hg⟩ w

theorem commute_normalizer [Finite Q] (P : (action L).IntertwiningMap (action L))
    {g : Equiv.Perm Q} (hg : g ∈ Subgroup.normalizer L.mlt) :
    Commute P.toLinearMap (whole Q g * P.toLinearMap * whole Q g⁻¹) := by
  let B := whole Q g * P.toLinearMap * whole Q g⁻¹
  have hB (h : L.mlt) : B ∘ₗ action L h = action L h ∘ₗ B := by
    let a := g⁻¹ * h.val * g
    have ha : a ∈ L.mlt := (Subgroup.mem_normalizer_iff''.mp hg _).mp h.property
    have he : whole Q g * whole Q a = whole Q h.val * whole Q g := by
      rw [← map_mul, ← map_mul, show g * a = h.val * g by
        unfold a; rw [← mul_assoc, mul_inv_cancel_left]]
    have he' : whole Q g⁻¹ * whole Q h.val = whole Q a * whole Q g⁻¹ := by
      rw [← map_mul, ← map_mul, show a * g⁻¹ = g⁻¹ * h.val by
        unfold a; rw [mul_assoc, mul_inv_cancel, mul_one]]
    change B * whole Q h.val = whole Q h.val * B
    unfold B
    rw [mul_assoc _ (whole Q g⁻¹), he', ← mul_assoc, mul_assoc (whole Q g),
      (intertwiner_commutes P ha).eq, ← mul_assoc, he, mul_assoc, mul_assoc, mul_assoc]
  let T : (action L).IntertwiningMap (action L) := ⟨B, hB⟩
  have h := permRep_commutative L.mlt.subtype L (fun g hg => ⟨⟨g, hg⟩, rfl⟩) P T
  exact congrArg (fun F : (action L).IntertwiningMap (action L) => F.toLinearMap) h

theorem projection_periodic [Finite Q] (P : (action L).IntertwiningMap (action L))
    (hp : P.comp P = P) {g : Equiv.Perm Q} (hg : g ∈ Subgroup.normalizer L.mlt)
    (hg₂ : g ^ 2 ∈ L.mlt) {k : ℕ} (hk : g ^ k = 1) :
    (P.toLinearMap * whole Q g) ^ (k + 2) = (P.toLinearMap * whole Q g) ^ 2 := by
  have hid : P.toLinearMap * P.toLinearMap = P.toLinearMap :=
    congrArg (fun F : (action L).IntertwiningMap (action L) => F.toLinearMap) hp
  refine compressed_period hid ?_ (commute_normalizer P hg) ?_ ?_
  · rw [← map_mul, inv_mul_cancel, map_one]
  · rw [← map_pow]
    exact intertwiner_commutes P hg₂
  rw [← map_pow, hk, map_one]

end Palomar.Character
