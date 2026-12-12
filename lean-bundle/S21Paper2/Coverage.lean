module
public import S21Paper2.Reflection
public import S21Paper2.Budget
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

theorem hit_H1 (hp : p ≥ 7) {x : K} (hx : Reg x) :
    ask 1 (H1 x) (List.replicate (p-1) cba) ≠ safe := by
  intro h
  have through (j : ℕ) (hj : j ≤ p-1) :
      echo 1 (orbit (j:K) x) (ray (p-1-j)) = safe := by
    induction j with
    | zero => simpa [orbit,ray,H1,ask] using h
    | succ j ih =>
      have prev := ih (by omega)
      rw [show p-1-j = p-1-(j+1)+1 by omega,ray_succ] at prev
      simp only [pass_cons,next_orbit,projective (1:K) (-1) (neg_ne_zero.mpr one_ne_zero)] at prev
      rw [Nat.cast_add_one]
      exact prev.2.2.2
  let u : K := -(2*x-1)⁻¹
  have eu : u*(2*x-1) = -1 := by simp [u,sub_ne_zero.mpr hx.2.2.2]
  have hu : u.val < p-1 := by
    have lt := u.val_lt
    by_contra bad
    have eq : (u.val:K)+1 = 0 := by
      rw [← Nat.cast_add_one,show u.val+1=p by omega,ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val] at eq
    apply mul_ne_zero (small hp).1 (sub_ne_zero.mpr hx.1.2)
    linear_combination (2*x-1)*eq-eu
  have last := through u.val hu.le
  rw [show p-1-u.val = p-1-u.val-1+1 by omega,ray_succ] at last
  have eq := (pass_cons _ _ _ _).mp ((pass_cons _ _ _ _).mp last).2
  have bmask := eq.1
  rw [gapB,ZMod.natCast_zmod_val] at bmask
  have zero : -u*(2*x-1)-1 = 0 := by linear_combination -eu
  simp [gb,bits,clear] at bmask
  apply bmask.2.2; linear_combination zero

theorem hit_H2 (hp : p ≥ 7) {x : K} (hx : Reg x) :
    ask 1 (H2 x) (List.replicate (p-1) bca) ≠ safe := by
  intro h
  apply hit_H1 hp (reflect_reg hx)
  change echo 1 _ (ray _) = _
  rw [← mirror_ray,reflection]
  unfold ask at h
  rw [h]; rfl

theorem attainable (hp : p ≥ 7) :
    ∃ t : Protocol p, ∀ y : K, Reg y → Wins y t (p-1) := by
  classical
  let Q := List.replicate (p-1) cba
  let f := fun x : K => ask 1 (H1 x) Q
  let decode := fun r => if h : ∃ x, f x = r then Classical.choose h else (0:K)
  refine ⟨.query Q (fun r => .done (decode r)),?_⟩
  intro y hy
  refine ⟨by simp [Q],?_⟩
  change decode (f y) = y
  have e : ∃ x, f x = f y := ⟨_,rfl⟩
  unfold decode
  rw [dite_eq_left e]
  exact (long_H1 hp hy (Classical.choose_spec e).symm).symm

theorem advance_affine (k : K) (w : List D) (r s : Z p) (y : K) :
    advance k (affine r s y) w = affine (advance k r w) (advance k s w) y := by
  induction w generalizing r s with
  | nil => rfl
  | cons d w ih =>
    change advance k (step k d (affine r s y)) w = _
    rw [step_affine,ih]; rfl

end Echo

