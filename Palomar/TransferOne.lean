module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Transfer

/-! # Transfer at one weakly closed involution in an abelian Sylow subgroup -/

@[expose] public section

namespace Palomar.Diagonal

variable {T : Type*} [Group T]

open scoped IsMulCommutative in
/-- An involution in an abelian Sylow 2-subgroup of a nonabelian simple group
has another conjugate there. Only fusion of powers of this involution is used. -/
theorem transfer_one [Finite T] [IsSimpleGroup T] (hna : ¬ IsMulCommutative T)
    (t : T) (ht : t * t = 1) (hne : t ≠ 1) (P : Sylow 2 T) (htP : t ∈ P)
    (hab : ∀ x ∈ P, ∀ y ∈ P, Commute x y)
    (hf : ∀ g : T, g * t * g⁻¹ ∈ P → g * t * g⁻¹ = t) : False := by
  have : IsMulCommutative P :=
    ⟨⟨fun x y => Subtype.ext (hab _ x.property _ y.property).eq⟩⟩
  have key (k : ℕ) (g : T) (hk : g⁻¹ * t ^ k * g ∈ P) :
      g⁻¹ * t ^ k * g = t ^ k := by
    have hpow : t ^ k = 1 ∨ t ^ k = t := by
      clear hk
      induction k with
      | zero => exact Or.inl (pow_zero _)
      | succ k ih =>
        rw [pow_succ]
        rcases ih with h | h
        · exact Or.inr (by rw [h, one_mul])
        · exact Or.inl (by rw [h, ht])
    rcases hpow with h | h
    · rw [h, mul_one, inv_mul_cancel]
    · rw [h] at hk ⊢
      simpa only [inv_inv] using hf g⁻¹ (by simpa only [inv_inv] using hk)
  let f : T →* P := MonoidHom.transfer (MonoidHom.id P)
  have hfval : f t = ⟨t, htP⟩ := by
    change MonoidHom.transfer (MonoidHom.id P) t = _
    rw [MonoidHom.transfer_eq_pow _ _ key]
    apply Subtype.ext
    change t ^ (P : Subgroup T).index = t
    rcases Nat.even_or_odd (P : Subgroup T).index with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (P.not_dvd_index ⟨k, by rw [hk, two_mul]⟩).elim
    · rw [hk, pow_succ, pow_mul, sq, ht, one_pow, one_mul]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with hb | hb
  · have hi := f.ker_eq_bot_iff.mp hb
    apply hna
    refine ⟨⟨fun x y => hi ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  · have hf1 : f t = 1 := (f.mem_ker).mp (by rw [hb]; exact Subgroup.mem_top _)
    exact hne (congrArg Subtype.val (hfval.symm.trans hf1))

end Palomar.Diagonal
