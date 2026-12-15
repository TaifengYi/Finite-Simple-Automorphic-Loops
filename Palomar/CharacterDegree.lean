module

public import Palomar.CharacterSelfDual

/-!
# Small and prime degrees

In a simple noncommutative loop, the point vectors belonging to the
identity and any two noncommuting elements are linearly independent on
each permutation constituent of degree greater than one. In particular
the degree is at least three. If the loop is also automorphic, the
inversion tests exclude every self-dual constituent of prime degree.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V : Type*} {L : Loop Q} [Fintype Q] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ L.mlt V}

omit [FiniteDimensional ℂ V] in
/-- The projected point vectors separate all points of a simple loop,
provided the summand has dimension greater than one. -/
theorem point_injective [DecidableEq Q] (hs : L.Simple)
    (f : ρ.IntertwiningMap (action L)) (r : (action L).IntertwiningMap ρ)
    (hr : ∀ v, r (f v) = v) (hd : 1 < Module.finrank ℂ V) :
    Function.Injective (fun x => r (Pi.single x 1)) := by
  let u (x : Q) := r (Pi.single x 1)
  let R (x y : Q) := u x = u y
  have he : Equivalence R :=
    ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩
  have hi : L.Invariant R := by
    intro g hg x y h
    have hh := congrArg (ρ (⟨g, hg⟩ : L.mlt)) (show u x = u y from h)
    unfold u at hh
    rw [← r.isIntertwining, ← r.isIntertwining] at hh
    simp only [action, permRep_single, Subgroup.coe_subtype] at hh
    exact hh
  rcases hs R he hi with h | h
  · exact fun _ _ hh => h hh
  exfalso
  let A := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (u L.e)
  have ha : Function.Surjective A := by
    intro v
    have hexp : f v = ∑ y, f v y • (Pi.single y 1 : Q → ℂ) := by
      funext z
      simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
    have hh := congrArg r hexp
    rw [hr, map_sum] at hh
    have hu (x : Q) : r (Pi.single x 1) = u L.e := h x L.e
    simp only [map_smul, hu] at hh
    refine ⟨∑ y, f v y, ?_⟩
    change (∑ y, f v y) • u L.e = v
    rw [Finset.sum_smul, ← hh]
  have heq := LinearMap.finrank_le_finrank_of_surjective ha
  rw [Module.finrank_self] at heq
  exact hd.not_ge heq

omit [FiniteDimensional ℂ V] in
/-- The difference between left and right multiplication by `x`
annihilates the vectors at `e` and `x`, but not the vector at any `y`
not commuting with `x`. Exchanging `x` and `y` gives independence. -/
theorem independent_noncommuting [DecidableEq Q] (hs : L.Simple)
    (f : ρ.IntertwiningMap (action L)) (r : (action L).IntertwiningMap ρ)
    (hr : ∀ v, r (f v) = v) (hd : 1 < Module.finrank ℂ V) {x y : Q}
    (hxy : L.mul x y ≠ L.mul y x) :
    LinearIndependent ℂ ![r (Pi.single L.e 1), r (Pi.single x 1), r (Pi.single y 1)] := by
  let u (z : Q) := r (Pi.single z 1)
  have hi := point_injective hs f r hr hd
  have hl (a b : Q) : ρ (lx L a) (u b) = u (L.mul a b) := by
    unfold u
    rw [← r.isIntertwining]
    simp only [action, permRep_single, Subgroup.coe_subtype, lx_apply]
  have hu : u L.e ≠ 0 := by
    intro h
    have hzero (z : Q) : u z = 0 := by simpa [h] using (hl z L.e).symm
    exact hxy (hi ((hzero _).trans (hzero _).symm))
  let D (a : Q) := ρ (lx L a) - ρ (rx L a)
  have hD (a b : Q) : D a (u b) = u (L.mul a b) - u (L.mul b a) := by
    have h : ρ (rx L a) (u b) = u (L.mul b a) := by
      unfold u
      rw [← r.isIntertwining]
      simp only [action, permRep_single, Subgroup.coe_subtype, rx_apply]
    rw [show D a = _ from rfl, LinearMap.sub_apply, hl, h]
  rw [Fintype.linearIndependent_iff]
  intro c h i
  rw [Fin.sum_univ_three] at h
  change c 0 • u L.e + c 1 • u x + c 2 • u y = 0 at h
  have h₂ : c 2 = 0 := by
    have he := congrArg (D x) h
    simp only [map_add, map_smul, map_zero, hD, L.one_mul, L.mul_one, sub_self, smul_zero,
      zero_add] at he
    exact (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (hi.ne hxy))
  have h₁ : c 1 = 0 := by
    have he := congrArg (D y) h
    simp only [map_add, map_smul, map_zero, hD, L.one_mul, L.mul_one, sub_self, smul_zero,
      zero_add, add_zero] at he
    exact (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (hi.ne hxy.symm))
  have h₀ : c 0 = 0 := by
    rw [h₁, h₂, zero_smul, zero_smul, add_zero, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right hu
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with h | h | h
  · exact h ▸ h₀
  · exact h ▸ h₁
  exact h ▸ h₂

theorem three_le_degree (hs : L.Simple) (hnc : ¬L.Commutative)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) : 3 ≤ Module.finrank ℂ V := by
  classical
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  unfold Loop.Commutative at hnc
  push Not at hnc
  obtain ⟨x, y, hxy⟩ := hnc
  simpa only [Fintype.card_fin] using
    (independent_noncommuting hs f r hr hd hxy).fintype_card_le_finrank

/-- A self-dual permutation constituent of a simple noncommutative
automorphic loop cannot have prime degree. -/
theorem not_prime_of_selfDual [ρ.IsIrreducible] (ha : L.Automorphic)
    (hs : L.Simple) (hnc : ¬L.Commutative)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hself : ρ.character = fun p => ρ.character p⁻¹) :
    ¬ (Module.finrank ℂ V).Prime := by
  intro hp
  have hd := hp.one_lt
  have hd₃ := three_le_degree hs hnc f hf hd
  obtain ⟨z, hz, _, _, hg⟩ := inversion_constraints ha f hf hd
  have hdiv := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left (Module.finrank ℂ V) z)
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at hdiv
  have he := (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left (hg hs).ne'
  have hdvd := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_right (Module.finrank ℂ V) z)
  rw [Int.natAbs_natCast, he] at hdvd
  have hlt := tracePart_norm_lt hs f hf hd (L.inversion_ne_one ha hnc)
  rw [hz, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at hlt
  have hzero : z = 0 := by
    by_contra h
    exact (Nat.cast_lt.mp hlt).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hdvd)
  obtain ⟨m, hm⟩ := selfDual_trace ha f hf hself
  rw [hz, hzero, Int.cast_zero, eq_comm, sub_eq_zero] at hm
  have heven : Module.finrank ℂ V = 2 * m := by exact_mod_cast hm
  have hodd := hp.eq_two_or_odd
  omega

end Palomar.Character
