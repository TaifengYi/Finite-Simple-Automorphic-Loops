module

public import Palomar.ManuscriptChecks
public import Mathlib.LinearAlgebra.Matrix.Trace
import Palomar.BlocksLineField
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Further checks on projective and semilinear lifts

These computations belong to the manuscript audit, independently of Theorem 1.
-/

@[expose] public section

namespace Palomar.Manuscript
open Matrix Subgroup
open scoped MatrixGroups

variable {F : Type*} [Field F]

private theorem map_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : F ≃+* F) (r : F) : σ.mapMatrix (scalar ι r) = scalar ι (σ r) := by
  ext i j
  simp [scalar_apply, diagonal_apply, apply_ite σ]

/-- In dimension three a class fixed by squaring has a fixed lift to SL₃.
If the representative changes by a scalar s, multiply it by s⁻¹. -/
theorem fixed_representative (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ 2)
    (x : fixed σ) :
    ∃ g : SL(3,F), proj F g = x.val ∧
      Matrix.SpecialLinearGroup.mapEquiv (Fin 3) σ g = g := by
  let e := Matrix.SpecialLinearGroup.mapEquiv (Fin 3) σ
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (center SL(3,F)) x.val
  change proj F a = x.val at ha
  have h : proj F a = proj F (e a) := by
    change proj F a = fieldAction σ (proj F a)
    rw [ha]
    exact x.prop.symm
  let s := a⁻¹ * e a
  have hc : s ∈ center SL(3,F) := QuotientGroup.eq.mp h
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hs : e s = s * s := by
    apply Subtype.ext
    change σ.mapMatrix s.val = s.val * s.val
    rw [← hr, map_scalar, hσ, pow_two, map_mul]
  have he : e a = a * s := (mul_inv_cancel_left a (e a)).symm
  refine ⟨a * s⁻¹, ?_, ?_⟩
  · rw [← ha]
    apply QuotientGroup.eq.mpr
    rw [_root_.mul_inv_rev, inv_inv, _root_.mul_assoc, inv_mul_cancel, mul_one]
    exact hc
  · rw [map_mul, map_inv, hs, he, _root_.mul_inv_rev, ← _root_.mul_assoc, mul_inv_cancel_right]

/-- A fixed projective class has a representative over the prime subfield. -/
theorem subfield_representative (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ 2)
    (f : ZMod 2 →+* F) (x : fixed σ) :
    ∃ A : SL(3,ZMod 2), proj F (Matrix.SpecialLinearGroup.map f A) = x.val := by
  obtain ⟨g, hg, he⟩ := fixed_representative σ hσ x
  have h (i j : Fin 3) : ∃ t, f t = g.val i j := by
    have ha : σ (g.val i j) = g.val i j :=
      congrArg (fun k : SL(3,F) => k.val i j) he
    rw [hσ] at ha
    have hb : g.val i j * (g.val i j - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_two, ha, sub_self]
    rcases mul_eq_zero.mp hb with h₀ | h₁
    · exact ⟨0, (map_zero f).trans h₀.symm⟩
    · exact ⟨1, (map_one f).trans (sub_eq_zero.mp h₁).symm⟩
  choose a ha using h
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of a
  have heq : f.mapMatrix A = g.val := Matrix.ext (fun i j => ha i j)
  have hd : A.det = 1 := f.injective (by rw [f.map_det, heq, g.prop, map_one])
  exact ⟨⟨A, hd⟩, (congrArg (proj F) (Subtype.ext heq)).trans hg⟩

/-- The order bound on p. 10 is sharp for the ordinary field action.
This proves the index of 120 directly without a character table. -/
theorem field_order_exact [Fintype F] (hF : Fintype.card F = 4) (σ : F ≃+* F)
    (hσ : ∀ a : F, σ a = a ^ 2) :
    Nat.card (fixed σ) = 168 ∧ (fixed σ).index = 120 := by
  have c : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr (by rw [hF])
  let : CharP F 2 := c ▸ ringChar.charP F
  let f : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  choose k hk using subfield_representative σ hσ f
  have hinj : Function.Injective k := by
    intro x y h
    exact Subtype.ext ((hk x).symm.trans (by rw [h, hk]))
  have hu := Nat.card_le_card_of_injective k hinj
  rw [card_SL_field, ZMod.card, Fin.prod_univ_three] at hu
  have he : Nat.card (fixed σ) = 168 :=
    Nat.le_antisymm hu (field_order_bound hF σ).1
  have hi := (fixed σ).card_mul_index
  rw [he, card_psl_three_of_four hF] at hi
  exact ⟨he, by omega⟩

/-- Over every field of four elements the squaring automorphism exists
and has exactly the exceptional degree in the manuscript. -/
theorem field_order_example [Fintype F] (hF : Fintype.card F = 4) :
    ∃ σ : F ≃+* F, (∀ a : F, σ a = a ^ 2) ∧ fieldAction σ ≠ 1 ∧
      Nat.card (fixed σ) = 168 ∧ (fixed σ).index = 120 := by
  have c : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr (by rw [hF])
  let : CharP F 2 := c ▸ ringChar.charP F
  let σ := frobeniusEquiv F 2
  have hσ : ∀ a : F, σ a = a ^ 2 := fun _ => rfl
  exact ⟨σ, hσ, fieldAction_nontrivial hF σ hσ, field_order_exact hF σ hσ⟩

/-- Pages 12 and 14. In a semilinear involution, the scalar obtained by
squaring a lift belongs to the fixed field. The matrix need only be invertible. -/
theorem norm_scalar_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : F ≃+* F) (hσ : Function.Involutive σ) (M : (Matrix ι ι F)ˣ) (ν : F)
    (h : M.val * σ.mapMatrix M.val = scalar ι ν) : σ ν = ν := by
  have h' : M.val * (σ.mapMatrix M.val * M.val) = M.val * scalar ι ν := by
    rw [← Matrix.mul_assoc, h, scalar_comm ν (Commute.all _)]
  have he : σ.mapMatrix M.val * M.val = scalar ι ν := by
    have hh := congrArg (fun A => M.inv * A) h'
    simpa only [← Matrix.mul_assoc, M.inv_val, Matrix.one_mul] using hh
  have hi : σ.mapMatrix (σ.mapMatrix M.val) = M.val :=
    Matrix.ext (fun _ _ => hσ _)
  have hv : scalar ι (σ ν) = scalar ι ν := by
    rw [← map_scalar, ← h, map_mul, hi, h, he]
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa using congrArg (fun A => A i i) hv

/-- The two eigenspaces in the example on page 3. -/
abbrev Five := Fin 2 ⊕ Fin 3

/-- The trace of this involution is one, so even projective centralizers
centralize the chosen matrix. Both off-diagonal blocks then vanish. -/
theorem centralizer_blocks (hF : (2 : F) ≠ 0)
    (g : (Matrix Five Five F)ˣ) (c : F)
    (h : g.val * fromBlocks (-1 : Matrix (Fin 2) (Fin 2) F) 0 0 1 * g.inv =
      c • fromBlocks (-1 : Matrix (Fin 2) (Fin 2) F) 0 0 1) :
    c = 1 ∧ g.val.toBlocks₁₂ = 0 ∧ g.val.toBlocks₂₁ = 0 := by
  let z : Matrix Five Five F := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) F) 0 0 1
  change g.val * z * g.inv = c • z at h
  have ht : z.trace = 1 := by
    unfold z
    rw [trace_fromBlocks, trace_neg, trace_one, trace_one]
    norm_num
  have hc : c = 1 := by
    have hh := (trace_units_conj g z).symm.trans (congrArg trace h)
    rw [trace_smul, ht, smul_eq_mul, mul_one] at hh
    exact hh.symm
  rw [hc, one_smul] at h
  have hm : g.val * z = z * g.val := by
    have hh := congrArg (fun A => A * g.val) h
    simpa only [Matrix.mul_assoc, g.inv_val, Matrix.mul_one] using hh
  unfold z at hm
  rw [← fromBlocks_toBlocks g.val, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at hm
  have hz (a : F) (ha : a = -a) : a = 0 := by
    have he : 2 * a = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact ha
    exact (mul_eq_zero.mp he).resolve_left hF
  refine ⟨hc, ?_, ?_⟩
  · ext i j
    apply hz
    simpa using congrArg (fun A => A i j) hm.2.1
  · ext i j
    apply hz
    simpa using congrArg (fun A => A i j) hm.2.2.1.symm

section Semilinear
open Module

/-- The two fixed vectors in the linear algebra argument on p. 12
already span each vector over the larger field, in all characteristics. -/
theorem span_of_fixed {V : Type*} [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) {ω : F} (hω : σ ω ≠ ω)
    (u : V → V) (hu : Function.Involutive u)
    (hadd : ∀ v w, u (v + w) = u v + u w)
    (hsmul : ∀ (r : F) (v : V), u (r • v) = σ r • u v) :
    Submodule.span F {v | u v = v} = ⊤ := by
  let W := Submodule.span F {v | u v = v}
  have hp (v : V) : v + u v ∈ W := by
    apply Submodule.subset_span
    change u (v + u v) = v + u v
    rw [hadd, hu v, add_comm]
  apply Submodule.eq_top_iff'.mpr
  intro v
  have h := W.sub_mem (W.smul_mem (σ ω) (hp v)) (hp (ω • v))
  rw [hsmul, smul_add, add_sub_add_right_eq_sub, ← sub_smul] at h
  exact (W.smul_mem_iff (sub_ne_zero.mpr hω)).mp h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In matrix form the fixed basis gives a change of coordinates.
The argument applies in arbitrary finite dimension. -/
theorem fixed_basis (σ : F ≃+* F) (hσ : Function.Involutive σ)
    {ω : F} (hω : σ ω ≠ ω) (A : Matrix ι ι F) (hA : A * σ.mapMatrix A = 1) :
    ∃ X : (Matrix ι ι F)ˣ, A * σ.mapMatrix X.val = X.val := by
  let u (v : ι → F) := A *ᵥ (σ ∘ v)
  have hu : Function.Involutive u := by
    intro v
    have hm : σ ∘ u v = σ.mapMatrix A *ᵥ v := by
      have hx : σ ∘ u v = σ.mapMatrix A *ᵥ (σ ∘ (σ ∘ v)) :=
        funext (fun i => σ.toRingHom.map_mulVec A (σ ∘ v) i)
      rw [show σ ∘ (σ ∘ v) = v from funext (fun i => hσ (v i))] at hx
      exact hx
    change A *ᵥ (σ ∘ u v) = v
    rw [hm, mulVec_mulVec, hA, one_mulVec]
  have hadd (v w : ι → F) : u (v + w) = u v + u w := by
    have he : σ ∘ (v + w) = (σ ∘ v) + (σ ∘ w) := funext (fun i => map_add σ (v i) (w i))
    unfold u
    rw [he, mulVec_add]
  have hsmul (r : F) (v : ι → F) : u (r • v) = σ r • u v := by
    have he : σ ∘ (r • v) = σ r • (σ ∘ v) := funext (fun i => map_mul σ r (v i))
    unfold u
    rw [he, mulVec_smul]
  obtain ⟨S, hs, he, hl⟩ := exists_linearIndependent F {v | u v = v}
  rw [span_of_fixed σ hω u hu hadd hsmul] at he
  let b₀ : Basis S F (ι → F) := Basis.mk hl (by rw [Subtype.range_coe, he])
  let e := Pi.basisFun F ι
  let b := b₀.reindex (b₀.indexEquiv e)
  have hb (i : ι) : u (b i) = b i := by
    unfold b
    rw [Basis.reindex_apply]
    unfold b₀
    rw [Basis.mk_apply]
    exact hs (b₀.indexEquiv e |>.symm i).prop
  let X : (Matrix ι ι F)ˣ :=
    ⟨e.toMatrix b, b.toMatrix e, by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
      by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩
  refine ⟨X, ?_⟩
  have hx (i j : ι) : X.val i j = b j i := Pi.basisFun_repr F ι (b j) i
  ext i j
  simp only [Matrix.mul_apply, RingEquiv.mapMatrix_apply, Matrix.map_apply, hx]
  exact congrFun (hb j) i

/-- Full norm normalization and change of basis used on pp. 12 and 14.
Projectively the semilinear involution is conjugate to the field action. -/
theorem semilinear_normal_form [Finite F] [Nonempty ι]
    (σ : F ≃+* F) (hσ : Function.Involutive σ) {ω : F} (hω : σ ω ≠ ω)
    (M : (Matrix ι ι F)ˣ) (ν : F) (h : M.val * σ.mapMatrix M.val = scalar ι ν) :
    ∃ (a : F) (X : (Matrix ι ι F)ˣ), a ≠ 0 ∧ a • M.val = X.val * σ.mapMatrix X.inv := by
  have hn : ν ≠ 0 := by
    intro hv
    have hunit := M.isUnit.mul (M.isUnit.map σ.mapMatrix)
    rw [h, hv, map_zero] at hunit
    exact hunit.ne_zero rfl
  have hf : σ (ν⁻¹) = ν⁻¹ := by rw [map_inv₀, norm_scalar_fixed σ hσ M ν h]
  obtain ⟨a, ha⟩ := Projective.norm_exists σ.toRingHom hσ hω hf
  change a * σ a = ν⁻¹ at ha
  have ha₀ : a ≠ 0 := by
    intro hz
    exact inv_ne_zero hn (ha.symm.trans (by rw [hz, zero_mul]))
  have hs : σ.mapMatrix (a • M.val) = σ a • σ.mapMatrix M.val := by
    ext i j
    exact map_mul σ a _
  have hA : (a • M.val) * σ.mapMatrix (a • M.val) = 1 := by
    rw [hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha, h,
      smul_eq_diagonal_mul, ← scalar_apply, ← map_mul, inv_mul_cancel₀ hn, map_one]
  obtain ⟨X, hx⟩ := fixed_basis σ hσ hω _ hA
  refine ⟨a, X, ha₀, ?_⟩
  rw [← hx, Matrix.mul_assoc, ← map_mul, X.val_inv, map_one, Matrix.mul_one]

end Semilinear

/-- The rationality calculation following the Lang–Steinberg equation on p. 26. -/
theorem lang_solution_fixed {G : Type*} [Group G] (τ : G →* G)
    (a b : G) (ha : a * τ a = 1) (hb : a = b * (τ b)⁻¹) : τ (τ b) = b := by
  rw [hb, map_mul, map_inv, ← _root_.mul_assoc, inv_mul_cancel_right] at ha
  exact (mul_inv_eq_one.mp ha).symm

end Palomar.Manuscript
