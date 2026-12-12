module
public import S21Paper2.Classes
public import S21Paper2.Orbit
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def swap (z : Z p) : Z p := (z.1,z.1-z.2.1,-z.2.2.2,-z.2.2.1)
def mirror : D → D
  | A => A | B => C | C => B | a => a | b => c | c => b
def flipM (m : Mask) : Mask := (m.1,m.2.2,m.2.1)
def flipR (r : Reply) : Reply := (r.1,flipM r.2)

theorem swap_step (d : D) (z : Z p) : step 1 (mirror d) (swap z) = swap (step 1 d z) := by
  rcases z with ⟨x,y,u,v⟩
  cases d <;> simp only [step,swap,mirror,Prod.mk.injEq] <;> (repeat' constructor) <;> ring

theorem swap_mask (z : Z p) : mask (swap z) = flipM (mask z) := by
  rw [calc_mask (swap z) z.1 (-z.2.1) (z.2.1-z.1) rfl
      (by dsimp only [swap]; ring) (by dsimp only [swap]; ring)]
  rfl

theorem flip_clear (m : Mask) : flipM m = clear ↔ m = clear := by
  rcases m with ⟨i,j,k⟩; simp [flipM,clear,and_comm]

theorem flip_shift (r : Reply) : shift 1 (flipR r) = flipR (shift 1 r) := by
  have h : flipR r = safe ↔ r = safe := by
    rcases r with ⟨i,m⟩; simp [safe,flipR,flip_clear]
  simp only [shift,h]
  split <;> rfl

theorem reflect_echo (z : Z p) (ds : List D) :
    echo 1 (swap z) (ds.map mirror) = flipR (echo 1 z ds) := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,echo,swap_step,swap_mask,flip_clear,ih,flip_shift]
    split <;> rfl

theorem reflection (y : K) (ds : List D) :
    echo 1 (H1 (1-y)) (ds.map mirror) = flipR (echo 1 (H2 y) ds) := by
  rw [← reflect_echo,show swap (H2 y) = H1 (1-y) by
    simp only [swap,H2,H1,Prod.mk.injEq]; (repeat' constructor) <;> ring]

theorem reflect_reg {y : K} (hy : Reg y) : Reg (1-y) := by
  obtain ⟨⟨e0,e1⟩,en,e2,eh⟩ := hy
  refine ⟨⟨sub_ne_zero.mpr e1.symm,?_⟩,?_,?_,?_⟩
  · intro e; apply e0; linear_combination -e
  · intro e; apply e2; linear_combination -e
  · intro e; apply en; linear_combination -e
  · intro e; apply eh; linear_combination -e

theorem mirror_ray (n : ℕ) :
    (flat (List.replicate n bca)).map mirror = ray n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,ray_succ]
    change ([b,c,a] ++ flat (List.replicate n bca)).map mirror = _
    rw [List.map_append,ih]; rfl

theorem long_H2 (hp : p ≥ 7) {x y : K} (hx : Reg x)
    (h : ask 1 (H2 x) (List.replicate (p-1) bca) =
         ask 1 (H2 y) (List.replicate (p-1) bca)) : x = y := by
  have e : 1-x = 1-y := by
    apply long_H1 hp (reflect_reg hx)
    change echo 1 _ (ray _) = echo 1 _ (ray _)
    rw [← mirror_ray,reflection,reflection]
    exact congrArg flipR h
  linear_combination -e

theorem singleton_H1 (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z)
    (h : StageB z (H1 x)) : z = H1 x := by
  have e := ((class_H1 hp hx hz).mp (refines h)).2
  have t := h (List.replicate (p-1) cba)
  rw [e] at t
  exact e.trans (congrArg H1 (long_H1 hp hx t.symm).symm)

theorem singleton_H2 (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z)
    (h : StageB z (H2 x)) : z = H2 x := by
  have e := ((class_H2 hp hx hz).mp (refines h)).2
  have t := h (List.replicate (p-1) bca)
  rw [e] at t
  exact e.trans (congrArg H2 (long_H2 hp hx t.symm).symm)

theorem short_H1 (hp : p ≥ 7) {y : K} (hy : Reg y) :
    ask 1 (H1 y) [cba,ACB] = if 2*y = -1 then (6,m1) else safe := by
  have e := (testH1 hp y hy).2 cba (by decide)
  have pass : echo 1 (H1 y) [c,b,a] = safe := of_decide_eq_true e
  have ⟨h2,h3,_⟩ := small hp
  obtain ⟨⟨e0,e1⟩,en,e2,eh⟩ := hy
  let z := advance 1 (H1 y) [c,b,a]
  change echo 1 (H1 y) ([c,b,a] ++ [A,C,B]) = _
  rw [concat,ite_eq_left pass]
  have ta : mask (step 1 A z) = clear := by
    rw [calc_mask _ (-2*(y-1)) (2*y-1) (-1)
      (by dsimp [z,advance,step,H1]; ring) (by dsimp [z,advance,step,H1]; ring)
      (by dsimp [z,advance,step,H1]; ring)]
    simp [bits,clear,h2,sub_eq_zero,e1,eh]
  have tc : mask (step 1 C (step 1 A z)) = clear := by
    rw [calc_mask _ (2-y) (2*(2*y-1)) (-3*y)
      (by dsimp [z,advance,step,H1]; ring) (by dsimp [z,advance,step,H1]; ring)
      (by dsimp [z,advance,step,H1]; ring)]
    simp [bits,clear,h2,h3,sub_eq_zero,e2.symm,eh,e0]
  have tb : mask (step 1 B (step 1 C (step 1 A z))) = bits (2*y+1) (-y) (-y-1) := by
    apply calc_mask <;> dsimp [z,advance,step,H1] <;> ring
  have ny : -y ≠ 1 := by intro g; apply en; linear_combination -g
  change shift 3 (echo 1 z [A,C,B]) = _
  by_cases q : 2*y = -1 <;>
    simp [echo,ta,tc,tb,bits,clear,shift,safe,m1,e0,ny,sub_eq_zero,add_eq_zero_iff_eq_neg,q]

theorem short_H2 (hp : p ≥ 7) {y : K} (hy : Reg y) :
    ask 1 (H2 y) [bca,ABC] = if 2*y = 3 then (6,m1) else safe := by
  have eq := reflection y [b,c,a,A,B,C]
  change ask 1 (H1 (1-y)) [cba,ACB] = flipR (ask 1 (H2 y) [bca,ABC]) at eq
  rw [short_H1 hp (reflect_reg hy)] at eq
  have iff : 2*(1-y) = -1 ↔ 2*y = 3 := by constructor <;> intro e <;> linear_combination -e
  simp only [iff] at eq
  have ee := congrArg flipR eq.symm
  by_cases h : 2*y = 3
  · rw [ite_eq_left h] at ee ⊢; exact ee
  · rw [ite_eq_right h] at ee ⊢; exact ee

end Echo
