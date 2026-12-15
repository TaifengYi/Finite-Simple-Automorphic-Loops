module

public import Palomar.CharacterEven
public import Palomar.InnerRotation

/-!
# Two contractions of the loop multiplication table

The invert-and-translate permutations `Pₓ = Lₓ R_{x⁻¹}⁻¹` are products
of inversion labels. Their character sum on a permutation constituent
of degree `d` is `n t² / d`, where `t` is its inversion trace.

Exchanging summation variables yields the same formula on the inner
mappings `Tᵧ = Lᵧ⁻¹ Rᵧ`, with inversion inserted in the trace. This
identity does not require associativity or the inverse property.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V : Type*} {L : Loop Q} [Fintype Q] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ L.mlt V}

/-- Character values at displacements depend only on the orbital. -/
theorem displacement_invariant (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    {g : Equiv.Perm Q} (hg : g ∈ L.mlt) (x y : Q) :
    ρ.character (lx L (g y) * (lx L (g x))⁻¹) = ρ.character (lx L y * (lx L x)⁻¹) := by
  obtain ⟨P, hp, hc⟩ := exists_projection L f hf
  rw [hc, hc, hp.invariant _ hg]

theorem tracePart_conj (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    {g : Equiv.Perm Q} (hg : g ∈ L.mlt) (a : Equiv.Perm Q) :
    tracePart (L := L) ρ.character (g * a * g⁻¹) = tracePart (L := L) ρ.character a := by
  rw [tracePart, tracePart]
  congr 1
  symm
  apply Fintype.sum_equiv g
  intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.Perm.mul_apply]
  exact (displacement_invariant f hf hg x (a x)).symm

theorem tracePart_mlt (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (g : L.mlt) : tracePart (L := L) ρ.character g.val = ρ.character g := by
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  have he : compressed f r g.val = ρ g := by
    apply LinearMap.ext
    intro v
    change r (action L g (f v)) = ρ g v
    rw [← f.isIntertwining, hr]
  rw [tracePart_eq f r hr, he]
  rfl

/-- The sum of the inversion labels belongs to the permutation commutant. -/
theorem label_sum (ha : L.Automorphic) :
    ∃ A : (action L).IntertwiningMap (action L),
      A.toLinearMap = ∑ x, whole Q (L.label ha x) := by
  let S := ∑ x, whole Q (L.label ha x)
  have hS (g : L.mlt) : S ∘ₗ action L g = action L g ∘ₗ S := by
    change S * whole Q g.val = whole Q g.val * S
    unfold S
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv g.val
    intro x
    rw [← map_mul, ← map_mul, L.label_equivariant ha g.property, mul_assoc, inv_mul_cancel,
      mul_one]
  exact ⟨⟨S, hS⟩, rfl⟩

/-- The projection onto an irreducible constituent is a simultaneous
eigenvector for right multiplication by every intertwiner. -/
theorem projection_scalar [ρ.IsIrreducible] (f : ρ.IntertwiningMap (action L))
    (r : (action L).IntertwiningMap ρ) (hr : ∀ v, r (f v) = v)
    (A : (action L).IntertwiningMap (action L)) :
    ∃ c : ℂ, (f.comp r).toLinearMap * A.toLinearMap = c • (f.comp r).toLinearMap := by
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2
      (r.comp (A.comp f))
  have hv (v : V) : c • v = r (A (f v)) :=
    congrArg (fun t : ρ.IntertwiningMap ρ => t v) hc
  let P := f.comp r
  have hcomm := permRep_commutative L.mlt.subtype L
    (fun g hg => ⟨⟨g, hg⟩, rfl⟩) P A
  have he (w : Q → ℂ) : f (r (A w)) = A (f (r w)) :=
    congrArg (fun t : (action L).IntertwiningMap (action L) => t w) hcomm
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro w
  change f (r (A w)) = c • f (r w)
  rw [← map_smul, hv, he (f (r w)), hr, he w]

/-- A scalar identity valid with any inserted permutation. -/
theorem label_trace_sum [ρ.IsIrreducible] (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    ∃ c : ℂ, ∀ a : Equiv.Perm Q,
      ∑ x, tracePart (L := L) ρ.character (L.label ha x * a) =
        c * tracePart (L := L) ρ.character a := by
  obtain ⟨A, hA⟩ := label_sum ha
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  obtain ⟨c, hc⟩ := projection_scalar f r hr A
  rw [hA] at hc
  refine ⟨c, fun a => ?_⟩
  simp only [tracePart_eq f r hr, compressed_trace, map_mul (whole Q), ← map_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, hc, smul_mul_assoc, map_smul, smul_eq_mul]

noncomputable def step (ha : L.Automorphic) (x : Q) : L.mlt :=
  ⟨L.coreStep ha x, L.coreStep_mem ha x⟩

/-- The first contraction, evaluated by a class sum. -/
theorem core_trace_sq [ρ.IsIrreducible] (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    (∑ x, ρ.character (step ha x)) * ρ.character 1 =
      (Nat.card Q : ℂ) * (tracePart (L := L) ρ.character (L.inversion ha)) ^ 2 := by
  obtain ⟨c, hc⟩ := label_trace_sum ha f hf
  have ht (x : Q) : tracePart (L := L) ρ.character (L.label ha x) =
      tracePart (L := L) ρ.character (L.inversion ha) :=
    tracePart_conj f hf (L.left_mem x) _
  have h1 : tracePart (L := L) ρ.character 1 = ρ.character 1 :=
    tracePart_mlt f hf 1
  have he := hc 1
  simp only [mul_one, ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1,
    ← Nat.card_eq_fintype_card] at he
  have hs (x : Q) : tracePart (L := L) ρ.character (L.label ha x * L.inversion ha) =
      ρ.character (step ha x) := tracePart_mlt f hf (step ha x)
  have hj := hc (L.inversion ha)
  simp only [hs] at hj
  rw [hj, mul_right_comm, ← he, mul_assoc, sq]

/-- Contracting by rows or by columns gives the same scalar.
After exchanging the two summation indices, the change of variables
`x ↦ J x` converts the displacements into inner mappings. -/
theorem trace_twist_eq_core (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    ∑ y, tracePart (L := L) ρ.character (L.twist y * L.inversion ha) =
      ∑ x, ρ.character (step ha x) := by
  let k (x y : Q) := ρ.character (lx L y * (lx L x)⁻¹)
  have hs (x : Q) : ρ.character (step ha x) =
      (Nat.card Q : ℂ)⁻¹ * ∑ y, k (L.mul y (L.inv x)) (L.mul x y) := by
    rw [← tracePart_mlt f hf, tracePart]
    congr 1
    symm
    apply Fintype.sum_equiv (L.right (L.inv x))
    intro y
    change k _ _ = k _ (L.coreStep ha x (L.right (L.inv x) y))
    rw [L.coreStep_translations ha, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
    rfl
  have ht (y : Q) : tracePart (L := L) ρ.character (L.twist y * L.inversion ha) =
      (Nat.card Q : ℂ)⁻¹ * ∑ x, k (L.mul y (L.inv x)) (L.mul x y) := by
    rw [tracePart]
    congr 1
    symm
    apply Fintype.sum_equiv (L.inversion ha)
    intro x
    change k _ _ = k (L.inv x) ((L.twist y * L.inversion ha) (L.inversion ha x))
    rw [← Equiv.Perm.mul_apply, mul_assoc, L.inversion_mul_self, mul_one]
    have hi : k (L.left y (L.inv x)) (L.left y (L.twist y x)) =
        k (L.inv x) (L.twist y x) := displacement_invariant f hf (L.left_mem y) _ _
    have he : L.left y (L.twist y x) = L.mul x y := by
      unfold Loop.twist
      rw [← Equiv.Perm.mul_apply, ← mul_assoc, (L.commute_left_right ha y).eq,
        mul_assoc, mul_inv_cancel, mul_one]
      rfl
    rw [he] at hi
    exact hi
  simp only [hs, ht, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The second contraction, a trace on the inner mappings. -/
theorem twist_trace_sq [ρ.IsIrreducible] (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    (∑ y, tracePart (L := L) ρ.character (L.twist y * L.inversion ha)) * ρ.character 1 =
      (Nat.card Q : ℂ) * (tracePart (L := L) ρ.character (L.inversion ha)) ^ 2 := by
  rw [trace_twist_eq_core ha f hf]
  exact core_trace_sq ha f hf

end Palomar.Character
