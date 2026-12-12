module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Echo
inductive D | A | B | C | a | b | c deriving DecidableEq
inductive W | ABC | ACB | BAC | BCA | CAB | CBA | cba | bca | cab | acb | bac | abc deriving DecidableEq
open D W
def letters : W → List D
  | ABC => [A,B,C]
  | ACB => [A,C,B]
  | BAC => [B,A,C]
  | BCA => [B,C,A]
  | CAB => [C,A,B]
  | CBA => [C,B,A]
  | cba => [c,b,a]
  | bca => [b,c,a]
  | cab => [c,a,b]
  | acb => [a,c,b]
  | bac => [b,a,c]
  | abc => [a,b,c]
def flat (Q : List W) := Q.flatMap letters
abbrev Z (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p
abbrev Mask := Bool × Bool × Bool
def clear : Mask := (false,false,false)
def m1 : Mask := (true,false,false)
def m2 : Mask := (false,true,false)
def m4 : Mask := (false,false,true)
def m7 : Mask := (true,true,true)
abbrev Reply := ℕ × Mask
def safe : Reply := (0,clear)

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def step (k : K) (d : D) (z : Z p) : Z p :=
  let (x,y,u,v) := z
  match d with
  | A => (x+v-u-2*k*x,y-u-k*x,u+k*x,v-k*x)
  | B => (x+v+k*(y-x),y-u-v-k*(y-x),u,v+k*(y-x))
  | C => (x-u-k*y,y-2*u-v-2*k*y,u+k*y,v)
  | a => (x-v+u,y+u,u-k*(x-v+u),v+k*(x-v+u))
  | b => (x-v,y+u+v,u,v-k*(y+u+2*v-x))
  | c => (x+u,y+2*u+v,u-k*(y+2*u+v),v)

def mask (z : Z p) : Mask :=
  (decide (z.1 = 0),decide (z.2.1-z.1 = 0),decide (-z.2.1 = 0))

def advance (k : K) (z : Z p) (w : List D) := w.foldl (fun s d => step k d s) z

def shift (n : ℕ) (r : Reply) : Reply :=
  if r = safe then safe else (n+r.1,r.2)

def echo (k : K) (z : Z p) : List D → Reply
  | [] => safe
  | d::ds =>
    let s := step k d z
    if mask s = clear then shift 1 (echo k s ds) else (1,mask s)

def ask (k : K) (z : Z p) (Q : List W) := echo k z (flat Q)
def guarded (k : K) (z : Z p) (ds : List D) : Sum (Z p) Reply :=
  let r := echo k z ds
  if r = safe then .inl (advance k z ds) else .inr r

def Legal (y : K) := y ≠ 0 ∧ y ≠ 1
def Reg (y : K) := Legal y ∧ y ≠ -1 ∧ y ≠ 2 ∧ 2*y ≠ 1
def Chart (z : Z p) := z.1 = 1 ∧ Legal z.2.1
def H1 (y : K) : Z p := (1,y,1-y,y)
def H2 (y : K) : Z p := (1,y,y-1,-y)
def H3 (y : K) : Z p := (1,y,-(y+1)/3,(2-y)/3)
def Jp (y : K) : Z p := (1,y,-1,1-y)
def Jm (y : K) : Z p := (1,y,-y,1)
def line (f : K → Z p) (z : Z p) := Reg z.2.1 ∧ z = f z.2.1
def StageB (z w : Z p) := ∀ Q, ask 1 z Q = ask 1 w Q
def fw : List W := [ABC,ACB,BAC,BCA,CAB,CBA]
def iw : List W := [cba,bca,cab,acb,bac,abc]
def survives (z : Z p) (w : W) := decide (ask 1 z [w] = safe)
def StageA (z w : Z p) := (∀ d ∈ iw, survives z d = survives w d) ∧
  ∀ Q, (∀ d ∈ Q, d ∈ fw) → ask 1 z Q = ask 1 w Q

theorem small (hp : p ≥ 7) : (2:K) ≠ 0 ∧ (3:K) ≠ 0 ∧ (5:K) ≠ 0 := by
  have h (n : ℕ) (hn : 0 < n) (hl : n < p) : (n:K) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hl
  exact ⟨by simpa using h 2 (by decide) (by omega),
    by simpa using h 3 (by decide) (by omega),by simpa using h 5 (by decide) (by omega)⟩

theorem shift_ne (n : ℕ) (r : Reply) : shift n r = safe ↔ r = safe := by
  rcases r with ⟨i,m⟩
  simp only [shift,safe,Prod.mk.injEq]
  split <;> simp_all; grind

theorem shift_add (n j : ℕ) (r : Reply) : shift n (shift j r) = shift (n+j) r := by
  by_cases e : r = safe
  · simp [e,shift]
  rw [shift, ite_eq_right (mt (shift_ne j r).mp e)]
  simp [shift,e,Nat.add_assoc]

theorem concat (k : K) (z : Z p) (u v : List D) :
    echo k z (u ++ v) = if echo k z u = safe then
      shift u.length (echo k (advance k z u) v) else echo k z u := by
  induction u generalizing z with
  | nil => simp [echo,advance,show ∀ r, shift 0 r = r from by
                    intro r; unfold shift; split <;> simp_all]
  | cons d u ih =>
    simp only [List.cons_append,echo,List.length_cons]
    by_cases e : mask (step k d z) = clear
    · simp only [e,ite_true,shift_ne,ih]
      split
      · rw [shift_add,Nat.add_comm]; rfl
      · rfl
    · simp [e,safe]

theorem stopped {k : K} {z : Z p} {u : List D} (h : echo k z u ≠ safe) (v : List D) :
    echo k z (u ++ v) = echo k z u := by rw [concat,ite_eq_right h]

theorem pass_cons (k : K) (z : Z p) (d : D) (u : List D) :
    echo k z (d::u) = safe ↔ mask (step k d z) = clear ∧ echo k (step k d z) u = safe := by
  rw [echo]
  by_cases h : mask (step k d z) = clear
  · simp only [h,ite_true,shift_ne,true_and]
  · simp [h,safe]

theorem hit_iff (z : Z p) : mask z ≠ clear ↔ z.1 = 0 ∨ z.2.1-z.1 = 0 ∨ -z.2.1 = 0 := by
  simp [mask,clear]; grind

theorem word_len (Q : List W) : (flat Q).length = 3*Q.length := by
  induction Q with
  | nil => rfl
  | cons w Q ih =>
    change (letters w ++ flat Q).length = _
    rw [List.length_append,ih,List.length_cons]
    have : (letters w).length = 3 := by cases w <;> rfl
    omega

def regular (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ \ {0,1,-1,2,1/2}

theorem mem_reg (hp : p ≥ 7) (y : K) : y ∈ regular p ↔ Reg y := by
  have h := (small hp).1
  simp [regular,Reg,Legal,-one_div,eq_div_iff h,mul_comm,not_or,and_assoc]

set_option linter.unusedSimpArgs false in
theorem reg_card (hp : p ≥ 7) : (regular p).card = p - 5 := by
  have ⟨h,t,_⟩ := small hp
  have a1 : (1:K) ≠ -1 := by intro e; apply h; linear_combination e
  have a2 : (1:K) ≠ 2 := by intro e; apply one_ne_zero (α:=K); linear_combination -e
  have a3 : (-1:K) ≠ 2 := by intro e; apply t; linear_combination -e
  have a4 : (-2:K) ≠ 1 := by intro e; apply t; linear_combination -e
  have a5 : (2:K)*2 ≠ 1 := by intro e; apply t; linear_combination e
  unfold regular
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ZMod.card]
  have nc : ({0,1,-1,2,1/2} : Finset K).card = 5 := by
    repeat rw [Finset.card_insert_of_notMem (by
      simp [-one_div,eq_div_iff h,a1,a2,a3,a4,a5,Ne.symm h,Ne.symm a2])]
    rfl
  rw [nc]

end Echo
