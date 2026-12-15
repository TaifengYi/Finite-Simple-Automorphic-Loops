module

public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Identities for a splitting automorphism of order dividing four

The local commutator calculation behind the fourth-power obstruction in Lemma 3.
No finiteness hypothesis is needed for these identities.
-/

@[expose] public section

namespace Palomar.Diagonal

variable {T : Type*} [Group T]

/-- The splitting equation obtained by expanding the fourth power on a coset. -/
def SplitsFour (α : MulAut T) : Prop :=
  ∀ x : T, x * α x * α (α x) * α (α (α x)) = 1

namespace SplitsFour

variable {α : MulAut T}

/-- The equation at an element and its square forces a commuting pair. -/
private theorem cross {a b c d : T} (h : a * b * c * d = 1)
    (h₂ : a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 = 1) :
    Commute (a * b) (b * c) := by
  have e : a * b * c = d⁻¹ := eq_inv_of_mul_eq_one_left h
  have f : a ^ 2 * b ^ 2 * c ^ 2 = (d ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h₂
  have g : a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 := by rw [f, e, inv_pow]
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := c)
  simpa only [sq, mul_assoc] using g

/-- If the commutator of each of two commuting pairs of factors lies in the
other pair, the mixed product has a central commutator. -/
private theorem paired {p q r s : T}
    (hpq : Commute p q) (hps : Commute p s) (hrq : Commute r q) (hrs : Commute r s)
    (hk : p * r * p⁻¹ * r⁻¹ = q * s * q⁻¹ * s⁻¹) :
    let d := r⁻¹ * s⁻¹
    let e := p⁻¹ * q⁻¹
    Commute (d * e * d⁻¹ * e⁻¹) d ∧ Commute (d * e * d⁻¹ * e⁻¹) e := by
  let k := p * r * p⁻¹ * r⁻¹
  have kp : Commute k p := by
    unfold k
    rw [hk]
    exact (((hpq.symm.mul_left hps.symm).mul_left hpq.symm.inv_left).mul_left
      hps.symm.inv_left)
  have kr : Commute k r := by
    unfold k
    rw [hk]
    exact (((hrq.symm.mul_left hrs.symm).mul_left hrq.symm.inv_left).mul_left
      hrs.symm.inv_left)
  have kq : Commute k q :=
    (((hpq.mul_left hrq).mul_left hpq.inv_left).mul_left hrq.inv_left)
  have ks : Commute k s :=
    (((hps.mul_left hrs).mul_left hps.inv_left).mul_left hrs.inv_left)
  have inv_comm (u v : T) (hu : Commute k u) (hv : Commute k v)
      (h : k = u * v * u⁻¹ * v⁻¹) :
      v⁻¹ * u⁻¹ * v * u = k⁻¹ := by
    calc
      _ = (v⁻¹ * u⁻¹) * k⁻¹ * (v⁻¹ * u⁻¹)⁻¹ := by rw [h]; group
      _ = _ := ((hv.symm.inv_left.mul_left hu.symm.inv_left).inv_right).mul_inv_cancel
  have he : (r⁻¹ * s⁻¹) * (p⁻¹ * q⁻¹) * (r⁻¹ * s⁻¹)⁻¹ * (p⁻¹ * q⁻¹)⁻¹ =
      k⁻¹ * k⁻¹ := by
    calc
      _ = (r⁻¹ * p⁻¹ * r * p) * (s⁻¹ * q⁻¹ * s * q) := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, inv_inv, inv_inv,
          hrs.symm.eq, hpq.symm.eq]
        have h₁ := hps.symm.inv_left.inv_right
        have h₂ := hrs.symm.inv_left
        have h₃ := hrq.symm.inv_left
        have h₄ := hps.symm.inv_left
        have h₅ := hpq.symm.inv_left
        simp only [mul_assoc, h₁.left_comm, h₂.left_comm, h₃.left_comm,
          h₄.left_comm, h₅.left_comm, hps.symm.left_comm]
      _ = _ := by rw [inv_comm p r kp kr rfl, inv_comm q s kq ks hk]
  dsimp only
  rw [he]
  have hd := (kr.inv_right.mul_right ks.inv_right).inv_left
  have hf := (kp.inv_right.mul_right kq.inv_right).inv_left
  exact ⟨hd.mul_left hd, hf.mul_left hf⟩

/-- For a four-splitting automorphism, the displacement of its square and
the conjugate displacement have a commutator centralizing both. -/
theorem displacement_commutator (h : SplitsFour α) (x : T) :
    let d := α (α x) * x⁻¹
    let e := x⁻¹ * d * x
    Commute (d * e * d⁻¹ * e⁻¹) d ∧ Commute (d * e * d⁻¹ * e⁻¹) e := by
  let a := α.symm x
  let b := x
  let c := α x
  let d := α (α x)
  have ha : α a = b := α.apply_symm_apply x
  have hf : a * b * c * d = 1 := by simpa only [ha] using h a
  have hr : c * b * a * d = 1 := by
    have h₁ : a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹ = 1 := by simpa only [map_inv, ha] using h a⁻¹
    have h₂ := congrArg (fun z : T => d⁻¹ * z⁻¹ * d) h₁
    simpa [mul_inv_rev, mul_assoc] using h₂
  have hf₂ : a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 = 1 := by
    simpa only [sq, map_mul, ha] using h (a * a)
  have hr₂ : c ^ 2 * b ^ 2 * a ^ 2 * d ^ 2 = 1 := by
    have h₁ : (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (c ^ 2)⁻¹ * (d ^ 2)⁻¹ = 1 := by
      simpa only [map_inv, sq, map_mul, ha] using h (a * a)⁻¹
    have h₂ := congrArg (fun z : T => (d ^ 2)⁻¹ * z⁻¹ * d ^ 2) h₁
    simpa [mul_inv_rev, mul_assoc] using h₂
  let p := a * b
  let q := c * b
  let r := b * a
  let s := b * c
  have he : a * b * c = c * b * a := mul_right_cancel (hf.trans hr.symm)
  have hpq : Commute p q := by
    change p * q = q * p
    simpa only [p, q, mul_assoc] using congrArg (· * b) he
  have hrs : Commute r s := by
    change r * s = s * r
    simpa only [r, s, mul_assoc] using congrArg (b * ·) he
  have hps : Commute p s := cross hf hf₂
  have hrq : Commute r q := (cross hr hr₂).symm
  have hp : α p = s := by rw [show p = a * b from rfl, map_mul, ha]
  have hq : α q = r⁻¹ := by
    change α (c * b) = (b * a)⁻¹
    rw [map_mul]
    change d * c = (b * a)⁻¹
    have hdc : d = (c * b * a)⁻¹ := eq_inv_of_mul_eq_one_right hr
    rw [hdc]
    group
  have hrr : α r = q := by rw [show r = b * a from rfl, map_mul, ha]
  have hs : α s = p⁻¹ := by
    change α (b * c) = (a * b)⁻¹
    rw [map_mul]
    change c * d = (a * b)⁻¹
    exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact hf)
  have hk : p * r * p⁻¹ * r⁻¹ = q * s * q⁻¹ * s⁻¹ := by
    have hf₃ := h (p * r)
    simp only [map_mul, hp, hrr, hs, hq, map_inv] at hf₃
    have hc := (hps.symm.mul_left hpq.symm).inv_right.mul_right
      ((hrs.symm.mul_left hrq.symm).inv_right)
    apply mul_right_cancel (b := s * q * s⁻¹ * q⁻¹)
    calc
      _ = p * r * (s * q) * (p⁻¹ * r⁻¹) * (s⁻¹ * q⁻¹) := by
        rw [mul_assoc (p * r) p⁻¹ r⁻¹, mul_assoc (s * q) s⁻¹ q⁻¹, mul_assoc (p * r),
          hc.symm.left_comm]
        simp only [mul_assoc]
      _ = 1 := hf₃
      _ = _ := by group
  have hdx : α (α x) * x⁻¹ = r⁻¹ * s⁻¹ := by
    change d * b⁻¹ = (b * a)⁻¹ * (b * c)⁻¹
    rw [eq_inv_of_mul_eq_one_right hr]
    group
  have hex : x⁻¹ * (α (α x) * x⁻¹) * x = p⁻¹ * q⁻¹ := by
    rw [hdx]
    change b⁻¹ * ((b * a)⁻¹ * (b * c)⁻¹) * b = (a * b)⁻¹ * (c * b)⁻¹
    group
  dsimp only
  rw [hex, hdx]
  exact paired hpq hps hrq hrs hk

end SplitsFour
end Palomar.Diagonal
