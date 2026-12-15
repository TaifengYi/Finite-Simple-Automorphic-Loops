module

public import Palomar.FourthPolar
public import Palomar.PrimePowers
public import Palomar.StableSylow

/-!
# Independent Sylow coordinates for the inverted elements

Write each group element as the product of an inverted factor and a fixed
factor for the square of the automorphism. Taking the p-parts of the two
factors gives a point in the stable Sylow p-subgroup. Taken together these
coordinates form a bijection, by the order of the Sylow subgroups.
-/

@[expose] public section

namespace Palomar.Diagonal.SplitsFour

open Subgroup

variable {G : Type*} [Group G] [Finite G] {α : MulAut G}

private theorem sylow_product_card
    (P : (p : (Nat.card G).primeFactors) → Sylow p.val G) :
    Nat.card G = Nat.card ((p : (Nat.card G).primeFactors) → P p) := by
  have hc (p : (Nat.card G).primeFactors) :
      Nat.card (P p) = p.val ^ (Nat.card G).factorization p.val := by
    let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact (P p).card_eq_multiplicity
  rw [Nat.card_pi]
  let z := fun p : (Nat.card G).primeFactors => p.val ^ (Nat.card G).factorization p.val
  refine Eq.trans (b := ∏ p, z p) ?_ (Finset.prod_congr rfl fun p _ => (hc p).symm)
  simp only [z, Finset.univ_eq_attach, Finset.prod_attach_index]
  exact Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne'

/-- Two inverted elements in the chosen Sylow subgroups for distinct
primes commute, as they are both powers of a single inverted element. -/
theorem sylow_coordinates (h : SplitsFour α) (ho : Odd (Nat.card G)) :
    ∃ P : (p : (Nat.card G).primeFactors) → Sylow p.val G,
      (∀ x : G, α (α x) = x⁻¹ → ∀ p, x ^ partExp (Nat.card G) p.val ∈ P p) ∧
      ∀ p q, p ≠ q → ∀ x y : G, x ∈ P p → y ∈ P q →
        α (α x) = x⁻¹ → α (α y) = y⁻¹ → Commute x y := by
  classical
  let ps := (Nat.card G).primeFactors
  let _ (p : ps) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let τ := α * α
  let m := fun p : ps => partExp (Nat.card G) p.val
  choose P hP using fun p : ps => stable_sylow α (h.fixed_free ho) p.val
  have hp (x : G) (hx : τ x = x⁻¹ ∨ τ x = x) (p : ps) : x ^ m p ∈ P p := by
    have hm : τ (x ^ m p) = (x ^ m p)⁻¹ ∨ τ (x ^ m p) = x ^ m p := by
      rw [map_pow]
      rcases hx with hx | hx
      · exact Or.inl (by rw [hx, inv_pow])
      · exact Or.inr (by rw [hx])
    obtain ⟨U, hu, hs, hx'⟩ := h.orbit_pair ho hm (part_pow x pow_card_eq_one' p.property)
    exact hP p U hu hs hx'
  refine ⟨P, fun x hx p => hp x (.inl hx) p, ?_⟩
  choose k b hk hb hkb using polar_decomposition ho τ h.fourth
  let F : G → (p : ps) → P p := fun g p =>
    ⟨k g ^ m p * b g ^ m p, (P p).1.mul_mem (hp _ (.inl (hk g)) p) (hp _ (.inr (hb g)) p)⟩
  have hi (g : G) (p : ps) : τ (k g ^ m p) = (k g ^ m p)⁻¹ := by rw [map_pow, hk, inv_pow]
  have hf (g : G) (p : ps) : τ (b g ^ m p) = b g ^ m p := by rw [map_pow, hb]
  have hinj : Function.Injective F := by
    intro g u he
    have hpp (p : ps) : k g ^ m p = k u ^ m p ∧ b g ^ m p = b u ^ m p :=
      polar_unique ho τ (hi g p) (hi u p) (hf g p) (hf u p)
        (congrArg Subtype.val (congrFun he p))
    have he₁ : k g = k u := eq_of_parts Nat.card_pos.ne' _ _
      pow_card_eq_one' pow_card_eq_one' (fun p hp' => (hpp ⟨p, hp'⟩).1)
    have he₂ : b g = b u := eq_of_parts Nat.card_pos.ne' _ _
      pow_card_eq_one' pow_card_eq_one' (fun p hp' => (hpp ⟨p, hp'⟩).2)
    exact (hkb g).symm.trans ((congrArg₂ (· * ·) he₁ he₂).trans (hkb u))
  have hsurj := ((Nat.bijective_iff_injective_and_card F).mpr
    ⟨hinj, sylow_product_card P⟩).surjective
  intro p q hpq x y hx hy hxi hyi
  let f : ps → G := fun r => if r = p then x else if r = q then y else 1
  have hm (r : ps) : f r ∈ P r := by
    unfold f
    split
    · subst r
      exact hx
    split
    · subst r
      exact hy
    · exact (P r).1.one_mem
  obtain ⟨g, hg⟩ := hsurj fun r => ⟨f r, hm r⟩
  have he (r : ps) (hr : τ (f r) = (f r)⁻¹) : k g ^ m r = f r :=
    (polar_unique ho τ (hi g r) hr (hf g r) (map_one τ)
      ((congrArg Subtype.val (congrFun hg r)).trans (mul_one (f r)).symm)).1
  have hx' : k g ^ m p = x := by
    have he' : f p = x := by simp [f]
    exact (he p (by rw [he']; exact hxi)).trans he'
  have hy' : k g ^ m q = y := by
    have he' : f q = y := by simp [f, hpq.symm]
    exact (he q (by rw [he']; exact hyi)).trans he'
  rw [← hx', ← hy']
  exact ((Commute.refl _).pow_left _).pow_right _

end Palomar.Diagonal.SplitsFour

