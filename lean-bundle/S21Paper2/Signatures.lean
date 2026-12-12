module
public import S21Paper2.Core
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

theorem end_echo (z : Z p) : echo 1 z [] = safe := rfl

def bits (r s t : K) : Mask := (decide (r=0),decide (s=0),decide (t=0))

theorem calc_mask (z : Z p) (r s t : K)
    (hr : z.1 = r) (hs : z.2.1-z.1 = s) (ht : -z.2.1 = t) :
    mask z = bits r s t := by unfold mask; rw [hs,ht,hr]; rfl

theorem front (k : K) (z : Z p) (d : D) (u : List D) (r : Reply)
    (h : echo k z (d::u) = r) :
    mask (step k d z) = if r.1 = 1 then r.2 else clear := by
  subst r
  rw [echo]
  split
  · rename_i e
    rw [e]
    have pos (s : Z p) (w : List D) : echo k s w = safe ∨ 0 < (echo k s w).1 := by
      cases w with
      | nil => exact .inl rfl
      | cons d' ds => simp only [echo,shift]; split_ifs <;> simp
    rcases pos (step k d z) u with h|h
    · simp [h,shift,safe]
    · unfold shift; split <;> simp [safe]; omega
  · rfl

def start (w : W) : D :=
  match w with
  | ABC | ACB => A
  | BAC | BCA => B
  | CAB | CBA => C
  | abc | acb => a
  | bac | bca => b
  | cab | cba => c

theorem get_front {z : Z p} {w : W} {r : Reply} (h : ask 1 z [w] = r) :
    mask (step 1 (start w) z) = if r.1 = 1 then r.2 else clear := by
  cases w <;> exact front 1 z _ _ _ h

theorem refines {z t : Z p} (h : StageB z t) : StageA z t :=
  ⟨fun d _ => by unfold survives; rw [h], fun Q _ => h Q⟩

def Fixed (f : K → Z p) (sig : W → Reply) : Prop :=
  ∀ y, Reg y → ∀ w Q, ask 1 (f y) (w::Q) = sig w

def Half (f : K → Z p) (sig : W → Reply) (ps : List W) : Prop :=
  ∀ y, Reg y → (∀ w ∈ fw, ∀ Q, ask 1 (f y) (w::Q) = sig w) ∧
    ∀ w ∈ iw, survives (f y) w = decide (w ∈ ps)

theorem sameB {f : K → Z p} {sig} (hf : Fixed f sig) {x y : K} (hx : Reg x) (hy : Reg y) :
    StageB (f x) (f y) := by
  rintro (_|⟨w,Q⟩)
  · rfl
  · rw [hf x hx,hf y hy]

theorem sameA {f : K → Z p} {sig ps} (hf : Half f sig ps) {x y : K} (hx : Reg x) (hy : Reg y) :
    StageA (f x) (f y) := by
  refine ⟨fun w hw => by rw [(hf x hx).2 w hw,(hf y hy).2 w hw], ?_⟩
  rintro (_|⟨w,Q⟩) h
  · rfl
  · have hw := h w (by simp)
    rw [(hf x hx).1 w hw,(hf y hy).1 w hw]


def sigH1 : W → Reply
  | ABC => (1,m2)
  | ACB => (1,m2)
  | BAC => (1,m4)
  | BCA => (1,m4)
  | CAB => (1,m1)
  | CBA => (1,m1)
  | cba => safe
  | bca => (3,m1)
  | cab => (3,m2)
  | acb => safe
  | bac => safe
  | abc => (3,m4)

theorem testH1 (hp : p ≥ 7) : Half H1 sigH1 [cba,acb,bac] (p := p) := by
  intro y hy
  obtain ⟨⟨e0,e1⟩,en,e2,eh⟩ := hy
  have ⟨h2,h3,_⟩ := small hp
  have n1 : y-1 ≠ 0 := sub_ne_zero.mpr e1
  have n2 : y-2 ≠ 0 := sub_ne_zero.mpr e2
  have ny : -y ≠ 1 := by intro e; apply en; linear_combination -e
  have nn : y+1 ≠ 0 := by intro e; apply en; linear_combination e
  have nh : 2*y-1 ≠ 0 := sub_ne_zero.mpr eh
  have tA : mask (step 1 A (H1 y)) = m2 := by
    rw [calc_mask _ (2*(y - 1)) (0) (-2*(y - 1)) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tB : mask (step 1 B (H1 y)) = m4 := by
    rw [calc_mask _ (2*y) (-2*y) (0) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tC : mask (step 1 C (H1 y)) = m1 := by
    rw [calc_mask _ (0) (-2) (2) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tc : mask (step 1 c (H1 y)) = clear := by
    rw [calc_mask _ (2 - y) (y) (-2) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tcb : mask (step 1 b (step 1 c (H1 y))) = clear := by
    rw [calc_mask _ (-2*(y - 1)) (2*y - 1) (-1) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tcba : mask (step 1 a (step 1 b (step 1 c (H1 y)))) = clear := by
    rw [calc_mask _ (-2*y) (y) (y) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tbca : mask (step 1 a (step 1 c (step 1 b (H1 y)))) ≠ clear := by
    rw [hit_iff]
    left; dsimp only [step,H1]; ring
  have tcab : mask (step 1 b (step 1 a (step 1 c (H1 y)))) ≠ clear := by
    rw [hit_iff]
    right; left; dsimp only [step,H1]; ring
  have ta : mask (step 1 a (H1 y)) = clear := by
    rw [calc_mask _ (-2*(y - 1)) (2*y - 1) (-1) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tac : mask (step 1 c (step 1 a (H1 y))) = clear := by
    rw [calc_mask _ (1 - y) (2*y) (-y - 1) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tacb : mask (step 1 b (step 1 c (step 1 a (H1 y)))) = clear := by
    rw [calc_mask _ (-1) (2) (-1) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tb : mask (step 1 b (H1 y)) = clear := by
    rw [calc_mask _ (1 - y) (2*y) (-y - 1) (by dsimp only [step,H1])
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tba : mask (step 1 a (step 1 b (H1 y))) = clear := by
    rw [calc_mask _ (2 - y) (y) (-2) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tbac : mask (step 1 c (step 1 a (step 1 b (H1 y)))) = clear := by
    rw [calc_mask _ (1 - y) (1 - y) (2*(y - 1)) (by dsimp only [step,H1] <;> ring)
      (by dsimp only [step,H1] <;> ring) (by dsimp only [step,H1] <;> ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tabc : mask (step 1 c (step 1 b (step 1 a (H1 y)))) ≠ clear := by
    rw [hit_iff]
    right; right; dsimp only [step,H1]; ring
  constructor
  · intro w hw Q
    simp [fw] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ask,flat,letters,echo,tA,sigH1,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tA,sigH1,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tB,sigH1,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tB,sigH1,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tC,sigH1,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tC,sigH1,m1,m2,m4,clear,shift,safe]
  · intro w hw
    simp [iw] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [survives,ask,flat,letters,pass_cons,tc, tcb, tcba,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,tb, tbca,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,tc, tcab,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,ta, tac, tacb,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,tb, tba, tbac,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,ta, tabc,end_echo]

def sigH2 : W → Reply
  | ABC => (1,m4)
  | ACB => (1,m4)
  | BAC => (1,m1)
  | BCA => (1,m1)
  | CAB => (1,m2)
  | CBA => (1,m2)
  | cba => (3,m1)
  | bca => safe
  | cab => safe
  | acb => (3,m2)
  | bac => (3,m4)
  | abc => safe

theorem testH2 (hp : p ≥ 7) : Half H2 sigH2 [bca,cab,abc] (p := p) := by
  intro y hy
  obtain ⟨⟨e0,e1⟩,en,e2,eh⟩ := hy
  have ⟨h2,h3,_⟩ := small hp
  have n1 : y-1 ≠ 0 := sub_ne_zero.mpr e1
  have n2 : y-2 ≠ 0 := sub_ne_zero.mpr e2
  have ny : -y ≠ 1 := by intro e; apply en; linear_combination -e
  have nn : y+1 ≠ 0 := by intro e; apply en; linear_combination e
  have nh : 2*y-1 ≠ 0 := sub_ne_zero.mpr eh
  have tA : mask (step 1 A (H2 y)) = m4 := by
    rw [calc_mask _ (-2*y) (2*y) (0) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tB : mask (step 1 B (H2 y)) = m1 := by
    rw [calc_mask _ (0) (2) (-2) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tC : mask (step 1 C (H2 y)) = m2 := by
    rw [calc_mask _ (-2*(y - 1)) (0) (2*(y - 1)) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tcba : mask (step 1 a (step 1 b (step 1 c (H2 y)))) ≠ clear := by
    rw [hit_iff]
    left; dsimp only [step,H2]; ring
  have tb : mask (step 1 b (H2 y)) = clear := by
    rw [calc_mask _ (y + 1) (-2) (1 - y) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tbc : mask (step 1 c (step 1 b (H2 y))) = clear := by
    rw [calc_mask _ (2*y) (-1) (1 - 2*y) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tbca : mask (step 1 a (step 1 c (step 1 b (H2 y)))) = clear := by
    rw [calc_mask _ (2*(y - 1)) (1 - y) (1 - y) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tc : mask (step 1 c (H2 y)) = clear := by
    rw [calc_mask _ (y) (y - 2) (-2*(y - 1)) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tca : mask (step 1 a (step 1 c (H2 y))) = clear := by
    rw [calc_mask _ (y + 1) (-2) (1 - y) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tcab : mask (step 1 b (step 1 a (step 1 c (H2 y)))) = clear := by
    rw [calc_mask _ (y) (-2*y) (y) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tacb : mask (step 1 b (step 1 c (step 1 a (H2 y)))) ≠ clear := by
    rw [hit_iff]
    right; left; dsimp only [step,H2]; ring
  have tbac : mask (step 1 c (step 1 a (step 1 b (H2 y)))) ≠ clear := by
    rw [hit_iff]
    right; right; dsimp only [step,H2]; ring
  have ta : mask (step 1 a (H2 y)) = clear := by
    rw [calc_mask _ (2*y) (-1) (1 - 2*y) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tab : mask (step 1 b (step 1 a (H2 y))) = clear := by
    rw [calc_mask _ (y) (y - 2) (-2*(y - 1)) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tabc : mask (step 1 c (step 1 b (step 1 a (H2 y)))) = clear := by
    rw [calc_mask _ (-1) (-1) (2) (by dsimp only [step,H2]; ring)
      (by dsimp only [step,H2]; ring) (by dsimp only [step,H2]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  constructor
  · intro w hw Q
    simp [fw] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ask,flat,letters,echo,tA,sigH2,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tA,sigH2,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tB,sigH2,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tB,sigH2,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tC,sigH2,m1,m2,m4,clear,shift,safe]
    · simp [ask,flat,letters,echo,tC,sigH2,m1,m2,m4,clear,shift,safe]
  · intro w hw
    simp [iw] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [survives,ask,flat,letters,pass_cons,tc, tcba,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,tb, tbc, tbca,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,tc, tca, tcab,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,ta, tacb,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,tb, tbac,end_echo]
    · simp [survives,ask,flat,letters,pass_cons,ta, tab, tabc,end_echo]

def sigH3 : W → Reply
  | ABC => (1,m1)
  | ACB => (1,m1)
  | BAC => (1,m2)
  | BCA => (1,m2)
  | CAB => (1,m4)
  | CBA => (1,m4)
  | cba => (1,m4)
  | bca => (1,m2)
  | cab => (1,m4)
  | acb => (1,m1)
  | bac => (1,m2)
  | abc => (1,m1)

theorem testH3 (hp : p ≥ 7) : Fixed H3 sigH3 (p := p) := by
  intro y hy
  obtain ⟨⟨e0,e1⟩,en,e2,eh⟩ := hy
  have ⟨h2,h3,_⟩ := small hp
  have n1 : y-1 ≠ 0 := sub_ne_zero.mpr e1
  have n2 : y-2 ≠ 0 := sub_ne_zero.mpr e2
  have ny : -y ≠ 1 := by intro e; apply en; linear_combination -e
  have nn : y+1 ≠ 0 := by intro e; apply en; linear_combination e
  have nh : 2*y-1 ≠ 0 := sub_ne_zero.mpr eh
  have tA : mask (step 1 A (H3 y)) = m1 := by
    rw [calc_mask _ (0) (2*(2*y - 1)/3) (-2*(2*y - 1)/3) (by dsimp only [step,H3]; field_simp; ring)
      (by dsimp only [step,H3]; field_simp; ring) (by dsimp only [step,H3]; field_simp; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tB : mask (step 1 B (H3 y)) = m2 := by
    rw [calc_mask _ (2*(y + 1)/3) (0) (-2*(y + 1)/3) (by dsimp only [step,H3]; field_simp; ring)
      (by dsimp only [step,H3]; field_simp; ring) (by dsimp only [step,H3]; field_simp; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tC : mask (step 1 C (H3 y)) = m4 := by
    rw [calc_mask _ (-2*(y - 2)/3) (2*(y - 2)/3) (0) (by dsimp only [step,H3]; field_simp; ring)
      (by dsimp only [step,H3]; field_simp; ring) (by dsimp only [step,H3]; field_simp; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tc : mask (step 1 c (H3 y)) = m4 := by
    rw [calc_mask _ (-(y - 2)/3) ((y - 2)/3) (0) (by dsimp only [step,H3]; field_simp; ring)
      (by dsimp only [step,H3]; field_simp; ring) (by dsimp only [step,H3]; field_simp; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tb : mask (step 1 b (H3 y)) = m2 := by
    rw [calc_mask _ ((y + 1)/3) (0) (-(y + 1)/3) (by dsimp only [step,H3]; field_simp; ring)
      (by dsimp only [step,H3]; field_simp; ring) (by dsimp only [step,H3]; field_simp; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have ta : mask (step 1 a (H3 y)) = m1 := by
    rw [calc_mask _ (0) ((2*y - 1)/3) (-(2*y - 1)/3) (by dsimp only [step,H3]; field_simp; ring)
      (by dsimp only [step,H3]; field_simp; ring) (by dsimp only [step,H3]; field_simp; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  intro w Q
  cases w
  · simp [ask,flat,letters,echo,tA,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tA,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tB,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tB,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tC,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tC,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tc,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tb,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tc,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,ta,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tb,sigH3,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,ta,sigH3,m1,m2,m4,clear,shift,safe]

def sigJp : W → Reply
  | ABC => (2,m1)
  | ACB => (2,m4)
  | BAC => (2,m1)
  | BCA => (2,m2)
  | CAB => (2,m4)
  | CBA => (2,m2)
  | cba => (1,m1)
  | bca => (1,m4)
  | cab => (1,m1)
  | acb => (1,m2)
  | bac => (1,m4)
  | abc => (1,m2)

theorem testJp (hp : p ≥ 7) : Fixed Jp sigJp (p := p) := by
  intro y hy
  obtain ⟨⟨e0,e1⟩,en,e2,eh⟩ := hy
  have ⟨h2,h3,_⟩ := small hp
  have n1 : y-1 ≠ 0 := sub_ne_zero.mpr e1
  have n2 : y-2 ≠ 0 := sub_ne_zero.mpr e2
  have ny : -y ≠ 1 := by intro e; apply en; linear_combination -e
  have nn : y+1 ≠ 0 := by intro e; apply en; linear_combination e
  have nh : 2*y-1 ≠ 0 := sub_ne_zero.mpr eh
  have tA : mask (step 1 A (Jp y)) = clear := by
    rw [calc_mask _ (1 - y) (2*y - 1) (-y) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tAB : mask (step 1 B (step 1 A (Jp y))) = m1 := by
    rw [calc_mask _ (0) (1) (-1) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tAC : mask (step 1 C (step 1 A (Jp y))) = m4 := by
    rw [calc_mask _ (1 - 2*y) (2*y - 1) (0) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tB : mask (step 1 B (Jp y)) = clear := by
    rw [calc_mask _ (1) (y) (-y - 1) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tBA : mask (step 1 A (step 1 B (Jp y))) = m1 := by
    rw [calc_mask _ (0) (y + 1) (-y - 1) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tBC : mask (step 1 C (step 1 B (Jp y))) = m2 := by
    rw [calc_mask _ (1 - y) (0) (y - 1) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tC : mask (step 1 C (Jp y)) = clear := by
    rw [calc_mask _ (2 - y) (y - 1) (-1) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tCA : mask (step 1 A (step 1 C (Jp y))) = m4 := by
    rw [calc_mask _ (-y) (y) (0) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tCB : mask (step 1 B (step 1 C (Jp y))) = m2 := by
    rw [calc_mask _ (2 - y) (0) (y - 2) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tc : mask (step 1 c (Jp y)) = m1 := by
    rw [calc_mask _ (0) (-1) (1) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tb : mask (step 1 b (Jp y)) = m4 := by
    rw [calc_mask _ (y) (-y) (0) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have ta : mask (step 1 a (Jp y)) = m2 := by
    rw [calc_mask _ (y - 1) (0) (1 - y) (by dsimp only [step,Jp]; ring)
      (by dsimp only [step,Jp]; ring) (by dsimp only [step,Jp]; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  intro w Q
  cases w
  · simp [ask,flat,letters,echo,tA, tAB,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tA, tAC,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tB, tBA,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tB, tBC,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tC, tCA,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tC, tCB,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tc,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tb,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tc,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,ta,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tb,sigJp,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,ta,sigJp,m1,m2,m4,clear,shift,safe]

def sigJm : W → Reply
  | ABC => (2,m2)
  | ACB => (2,m1)
  | BAC => (2,m2)
  | BCA => (2,m4)
  | CAB => (2,m1)
  | CBA => (2,m4)
  | cba => (1,m2)
  | bca => (1,m1)
  | cab => (1,m2)
  | acb => (1,m4)
  | bac => (1,m1)
  | abc => (1,m4)

theorem testJm (hp : p ≥ 7) : Fixed Jm sigJm (p := p) := by
  intro y hy
  obtain ⟨⟨e0,e1⟩,en,e2,eh⟩ := hy
  have ⟨h2,h3,_⟩ := small hp
  have n1 : y-1 ≠ 0 := sub_ne_zero.mpr e1
  have n2 : y-2 ≠ 0 := sub_ne_zero.mpr e2
  have ny : -y ≠ 1 := by intro e; apply en; linear_combination -e
  have nn : y+1 ≠ 0 := by intro e; apply en; linear_combination e
  have nh : 2*y-1 ≠ 0 := sub_ne_zero.mpr eh
  have tA : mask (step 1 A (Jm y)) = clear := by
    rw [calc_mask _ (y) (y - 1) (1 - 2*y) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tAB : mask (step 1 B (step 1 A (Jm y))) = m2 := by
    rw [calc_mask _ (2*y - 1) (0) (1 - 2*y) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tAC : mask (step 1 C (step 1 A (Jm y))) = m1 := by
    rw [calc_mask _ (0) (-1) (1) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tB : mask (step 1 B (Jm y)) = clear := by
    rw [calc_mask _ (y + 1) (-1) (-y) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tBA : mask (step 1 A (step 1 B (Jm y))) = m2 := by
    rw [calc_mask _ (y - 1) (0) (1 - y) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tBC : mask (step 1 C (step 1 B (Jm y))) = m4 := by
    rw [calc_mask _ (y + 1) (-y - 1) (0) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tC : mask (step 1 C (Jm y)) = clear := by
    rw [calc_mask _ (1) (y - 2) (1 - y) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,clear,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tCA : mask (step 1 A (step 1 C (Jm y))) = m1 := by
    rw [calc_mask _ (0) (y - 2) (2 - y) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tCB : mask (step 1 B (step 1 C (Jm y))) = m4 := by
    rw [calc_mask _ (y) (-y) (0) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tc : mask (step 1 c (Jm y)) = m2 := by
    rw [calc_mask _ (1 - y) (0) (y - 1) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m2,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have tb : mask (step 1 b (Jm y)) = m1 := by
    rw [calc_mask _ (0) (1) (-1) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m1,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  have ta : mask (step 1 a (Jm y)) = m4 := by
    rw [calc_mask _ (-y) (y) (0) (by dsimp only [step,Jm]; ring)
      (by dsimp only [step,Jm]; ring) (by dsimp only [step,Jm]; ring)]
    simp [bits,m4,mul_eq_zero,h2,h3,e0,n1,n2,nn,nh,e1,e2,en,eh,
      sub_eq_zero,add_eq_zero_iff_eq_neg,ny,Ne.symm en,Ne.symm eh,Ne.symm e1,Ne.symm e2,div_eq_zero_iff]
  intro w Q
  cases w
  · simp [ask,flat,letters,echo,tA, tAB,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tA, tAC,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tB, tBA,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tB, tBC,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tC, tCA,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tC, tCB,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tc,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tb,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tc,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,ta,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,tb,sigJm,m1,m2,m4,clear,shift,safe]
  · simp [ask,flat,letters,echo,ta,sigJm,m1,m2,m4,clear,shift,safe]

end Echo
