module
public import S21Paper2.Signatures
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def affine (r s : Z p) (y : K) : Z p :=
  (r.1+s.1*y,r.2.1+s.2.1*y,r.2.2.1+s.2.2.1*y,r.2.2.2+s.2.2.2*y)

theorem step_affine (k : K) (d : D) (r s : Z p) (y : K) :
    step k d (affine r s y) = affine (step k d r) (step k d s) y := by
  rcases r with ⟨x,t,u,v⟩
  rcases s with ⟨X,T,U,V⟩
  cases d <;> simp only [step,affine,Prod.mk.injEq] <;> (repeat' constructor) <;> ring

theorem generic_zero (r s y : K) (h : y ≠ -r/s) :
    decide (r+s*y = 0) = decide (r=0 ∧ s=0) := by
  by_cases hs : s = 0
  · simp [hs]
  · have e : r+s*y ≠ 0 := by
      intro eq; apply h; rw [eq_div_iff hs]; linear_combination eq
    simp [e,hs]

theorem generic_mask (r s : Z p) : ∃ (E : Finset K) (m : Mask), E.card ≤ 3 ∧
    ∀ y ∉ E, mask (affine r s y) = m := by
  rcases r with ⟨x,t,u,v⟩
  rcases s with ⟨X,T,U,V⟩
  refine ⟨{-x/X,-(t-x)/(T-X),-(-t)/(-T)},
    (decide (x=0 ∧ X=0),decide (t-x=0 ∧ T-X=0),decide (-t=0 ∧ -T=0)),?_,?_⟩
  · refine le_trans (Finset.card_insert_le _ _) ?_
    have h := Finset.card_insert_le (-(t-x)/(T-X)) ({-(-t)/(-T)} : Finset K)
    rw [Finset.card_singleton] at h
    omega
  · intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
    rw [calc_mask _ (x+X*y) ((t-x)+(T-X)*y) (-t+(-T)*y) rfl
         (by dsimp only [affine]; ring) (by dsimp only [affine]; ring)]
    unfold bits
    rw [generic_zero _ _ _ hy.1,generic_zero _ _ _ hy.2.1,generic_zero _ _ _ hy.2.2]

theorem generic_echo (k : K) (r s : Z p) (ds : List D) :
    ∃ (E : Finset K) (m : Reply), E.card ≤ 3*ds.length ∧
      ∀ y ∉ E, echo k (affine r s y) ds = m := by
  induction ds generalizing r s with
  | nil => exact ⟨∅,safe,by simp,fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨E,m,hE,he⟩ := generic_mask (step k d r) (step k d s)
    obtain ⟨T,o,hT,ht⟩ := ih (step k d r) (step k d s)
    refine ⟨E ∪ T,if m = clear then shift 1 o else (1,m),?_,?_⟩
    · rw [List.length_cons]; have := Finset.card_union_le E T; omega
    · intro y hy
      simp only [Finset.mem_union,not_or] at hy
      rw [echo,step_affine,he y hy.1,ht y hy.2]

inductive Protocol (p : ℕ) where
  | done (answer : ZMod p)
  | query (Q : List W) (next : Reply → Protocol p)

/-- Only the branch actually traversed is charged, including the entire specified query. -/
def Wins (y : K) : Protocol p → ℕ → Prop
  | .done x, _ => x = y
  | .query Q next, L => Q.length ≤ L ∧ Wins y (next (ask 1 (H1 y) Q)) (L-Q.length)

theorem capacity (t : Protocol p) (S : Finset K) (L : ℕ)
    (h : ∀ y ∈ S, Wins y t L) : S.card ≤ 9*L+1 := by
  induction t generalizing S L with
  | done x =>
    have sub : S ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (Eq.symm (h y hy))
    have := Finset.card_le_card sub
    rw [Finset.card_singleton] at this; omega
  | query Q next ih =>
    by_cases e : S = ∅
    · simp [e]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr e
    have lim := (h x hx).1
    obtain ⟨E,o,he,ho⟩ := generic_echo (1:K) (1,0,1,0) (0,1,-1,1) (flat Q)
    rw [word_len] at he
    have rest := ih o (S \ E) (L-Q.length) (by
      intro y hy
      obtain ⟨hy,ne⟩ := Finset.mem_sdiff.mp hy
      have eq : ask 1 (H1 y) Q = o := by
        simpa [ask,H1,affine,sub_eq_add_neg] using ho y ne
      have w := (h y hy).2
      rw [eq] at w
      exact w)
    have sub : S ⊆ (S \ E) ∪ E := by intro y hy; simp; grind
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega

theorem linear_budget (hp : p ≥ 7) (t : Protocol p) (L : ℕ)
    (h : ∀ y : K, Reg y → Wins y t L) : p-6 ≤ 9*L := by
  have bound := capacity t (regular p) L (fun y hy => h y ((mem_reg hp y).mp hy))
  rw [reg_card hp] at bound
  omega

end Echo
