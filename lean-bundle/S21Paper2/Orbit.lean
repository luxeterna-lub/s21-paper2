module
public import S21Paper2.Fiber
public import S21Paper2.Signatures
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def R0 (z : Z p) : Z p := (-z.2.1-z.2.2.2,-z.2.1,-z.2.2.1,z.1-z.2.1-2*z.2.2.2)
def N (z : Z p) : Z p := R0 z + z

theorem inverse_matrix (z : Z p) : advance 1 z [c,b,a] = R0 z := by
  rcases z with ⟨x,y,u,v⟩
  simp only [advance,List.foldl_cons,List.foldl_nil,step,R0,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem square_zero (z : Z p) : N (N z) = 0 := by
  rcases z with ⟨x,y,u,v⟩
  ext <;> simp [N,R0] <;> ring

theorem power (z : Z p) (j : ℕ) :
    R0^[j] z = scale ((-1:K)^j) (z - scale (j:K) (N z)) := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    rcases z with ⟨x,y,u,v⟩
    ext <;> simp [scale,N,R0,pow_succ] <;> ring

def orbit (j y : K) : Z p := (1+j*(2*y-1),y,1-y,y+j*(2*y-1))

theorem next_orbit (j y : K) :
    step 1 a (step 1 b (step 1 c (orbit j y))) = scale (-1) (orbit (j+1) y) := by
  simp only [step,scale,orbit,Prod.mk.injEq]
  (repeat' constructor) <;> ring

def gc (j y : K) := bits (j*(2*y-1)-y+2) y (-j*(2*y-1)-2)
def gb (j y : K) := bits (2-2*y) ((j+1)*(2*y-1)) (-j*(2*y-1)-1)
def ga (j y : K) := bits (-j*(2*y-1)-2*y) (j*(2*y-1)+y) y

theorem gapC (j y : K) : mask (step 1 c (orbit j y)) = gc j y := by
  unfold gc; apply calc_mask <;> dsimp only [step,orbit] <;> ring

theorem gapB (j y : K) : mask (step 1 b (step 1 c (orbit j y))) = gb j y := by
  unfold gb; apply calc_mask <;> dsimp only [step,orbit] <;> ring

theorem gapA (j y : K) : mask (step 1 a (step 1 b (step 1 c (orbit j y)))) = ga j y := by
  unfold ga; apply calc_mask <;> dsimp only [step,orbit] <;> ring

theorem next_equal {z t : Z p} {d : D} {w : List D}
    (h : echo 1 z (d::w) = echo 1 t (d::w)) :
    mask (step 1 d z) = mask (step 1 d t) ∧
    (mask (step 1 d z) = clear → echo 1 (step 1 d z) w = echo 1 (step 1 d t) w) := by
  have eq := (front 1 z d w _ h).trans (front 1 t d w _ rfl).symm
  refine ⟨eq,?_⟩
  intro e
  simp only [echo,← eq,e,ite_true] at h
  have inj : Function.Injective (shift 1) := by
    rintro ⟨i,m⟩ ⟨j,n⟩
    unfold shift
    split_ifs <;> simp_all only [safe,Prod.mk.injEq,Nat.add_right_inj] <;> grind
  exact inj h

theorem zeros {r s t u v w : K} (h : bits r s t = bits u v w) :
    (r = 0 → u = 0) ∧ (s = 0 → v = 0) ∧ (t = 0 → w = 0) := by
  simp [bits] at h; grind

theorem clear_of {r s t : K} (h : r ≠ 0) (e : s ≠ 0) (l : t ≠ 0) : bits r s t = clear := by
  simp [bits,clear,h,e,l]

theorem traverse (hp : p ≥ 7) {j x y : K} (hj : j+1 ≠ 0)
    (hx : Reg x) (ne : x ≠ y) (w : List D)
    (h : echo 1 (orbit j x) (c::b::a::w) = echo 1 (orbit j y) (c::b::a::w)) :
    -j*(2*x-1)-1 ≠ 0 ∧ echo 1 (orbit (j+1) x) w = echo 1 (orbit (j+1) y) w := by
  obtain ⟨h2,h3,_⟩ := small hp
  obtain ⟨⟨x0,x1⟩,_,_,xh⟩ := hx
  have diff := sub_ne_zero.mpr ne
  obtain ⟨e,l⟩ := next_equal h
  rw [gapC,gapC] at e
  rw [gapC] at l
  have c0 : gc j x = clear := by
    obtain ⟨r,_,t⟩ := zeros e
    refine clear_of ?_ x0 ?_
    · intro g; apply mul_ne_zero h3 diff
      linear_combination (2*x-1)*(r g)-(2*y-1)*g
    · intro g; apply mul_ne_zero (mul_ne_zero h2 h2) diff
      linear_combination (2*y-1)*g-(2*x-1)*(t g)
  obtain ⟨eb,lb⟩ := next_equal (l c0)
  rw [gapB,gapB] at eb
  rw [gapB] at lb
  have b3 : -j*(2*x-1)-1 ≠ 0 := by
    intro g; apply mul_ne_zero h2 diff
    linear_combination (2*y-1)*g-(2*x-1)*((zeros eb).2.2 g)
  have b0 : gb j x = clear := by
    refine clear_of ?_ (mul_ne_zero hj (sub_ne_zero.mpr xh)) b3
    intro g; apply mul_ne_zero h2 (sub_ne_zero.mpr x1); linear_combination -g
  obtain ⟨ea,la⟩ := next_equal (lb b0)
  rw [gapA,gapA] at ea
  rw [gapA] at la
  have a0 : ga j x = clear := by
    obtain ⟨r,s,_⟩ := zeros ea
    refine clear_of ?_ ?_ x0
    · intro g; apply mul_ne_zero h2 diff
      linear_combination (2*y-1)*g-(2*x-1)*(r g)
    · intro g; apply diff
      linear_combination (2*x-1)*(s g)-(2*y-1)*g
  have hnext := la a0
  rw [next_orbit,next_orbit,projective _ _ (neg_ne_zero.mpr one_ne_zero),
      projective _ _ (neg_ne_zero.mpr one_ne_zero)] at hnext
  exact ⟨b3,hnext⟩

def ray (n : ℕ) := flat (List.replicate n cba)
theorem ray_succ (n : ℕ) : ray (n+1) = c::b::a::ray n := by
  unfold ray flat; rw [List.replicate_succ]; rfl

theorem long_H1 (hp : p ≥ 7) {x y : K} (hx : Reg x)
    (h : ask 1 (H1 x) (List.replicate (p-1) cba) =
         ask 1 (H1 y) (List.replicate (p-1) cba)) : x = y := by
  by_contra ne
  have nz (j : ℕ) (hj : j < p-1) : (j:K)+1 ≠ 0 := by
    rw [← Nat.cast_add_one,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have through (j : ℕ) (hj : j ≤ p-1) :
      echo 1 (orbit (j:K) x) (ray (p-1-j)) = echo 1 (orbit (j:K) y) (ray (p-1-j)) := by
    induction j with
    | zero => simpa [orbit,ray,H1,ask] using h
    | succ j ih =>
      have prev := ih (by omega)
      rw [show p-1-j = p-1-(j+1)+1 by omega,ray_succ] at prev
      rw [Nat.cast_add_one]
      exact (traverse hp (nz j (by omega)) hx ne _ prev).2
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
  apply (traverse hp (nz _ hu) hx ne _ last).1
  rw [ZMod.natCast_zmod_val]
  linear_combination -eu

end Echo
