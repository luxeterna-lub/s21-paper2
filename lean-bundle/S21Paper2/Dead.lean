module
public import S21Paper2.Polynomials
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

theorem backH (hp : p ≥ 7) (k y : K) : Back k (H3 y) := by
  have h3 := (small hp).2.1
  simp only [Back,hit_iff,step,H3]
  refine ⟨Or.inl ?_,Or.inr (Or.inl ?_),Or.inr (Or.inr ?_)⟩ <;> field_simp <;> ring

theorem backP (k y : K) : Back k (Jp y) := by
  simp only [Back,hit_iff,step,Jp]
  refine ⟨Or.inr (Or.inl ?_),Or.inr (Or.inr ?_),Or.inl ?_⟩ <;> ring

theorem backM (k y : K) : Back k (Jm y) := by
  simp only [Back,hit_iff,step,Jm]
  refine ⟨Or.inr (Or.inr ?_),Or.inl ?_,Or.inr (Or.inl ?_)⟩ <;> ring

def Table (k y : K) (z : Z p) := Root y ∧
  ((z = H3 y ∧ center k) ∨ (z = Jp y ∧ threshold k y) ∨ (z = Jm y ∧ threshold k (1-y)))

theorem classify (hp : p ≥ 7) {k : K} (hk : k ≠ 1) (z : Z p) :
    Dead k z ↔ Chart z ∧ Table k z.2.1 z := by
  rcases z with ⟨x,y,u,v⟩
  constructor
  · rintro ⟨⟨rfl,hy⟩,hb,hf⟩
    refine ⟨⟨rfl,hy⟩,?_⟩
    rcases back_cases hp k y u v hy hb with e|e|e <;> rw [e] at hf
    · obtain ⟨r,t⟩ := (fwd_H3 hp k y hy hk).mp hf
      exact ⟨r,.inl ⟨e,t⟩⟩
    · obtain ⟨r,t⟩ := (fwd_Jp hp k y hy).mp hf
      exact ⟨r,.inr (.inl ⟨e,t⟩)⟩
    · obtain ⟨r,t⟩ := (fwd_Jm hp k y hy).mp hf
      exact ⟨r,.inr (.inr ⟨e,t⟩)⟩
  · rintro ⟨hz,r,ht⟩
    refine ⟨hz,?_⟩
    change ( _ = H3 y ∧ _) ∨ (_ = Jp y ∧ _) ∨ (_ = Jm y ∧ _) at ht
    rcases ht with ⟨e,t⟩|⟨e,t⟩|⟨e,t⟩ <;> rw [e]
    · exact ⟨backH hp k y,(fwd_H3 hp k y hz.2 hk).mpr ⟨r,t⟩⟩
    · exact ⟨backP k y,(fwd_Jp hp k y hz.2).mpr ⟨r,t⟩⟩
    · exact ⟨backM k y,(fwd_Jm hp k y hz.2).mpr ⟨r,t⟩⟩

theorem root_reg (hp : p ≥ 7) {y : K} (h : Root y) : Reg y := by
  have h3 := (small hp).2.1
  unfold Root at h
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro e; subst y; simp at h
  · intro e; subst y; simp at h
  · intro e; subst y; apply h3; linear_combination h
  · intro e; subst y; apply h3; linear_combination h
  · intro e; apply h3; linear_combination 4*h - (2*y-1)*e

theorem no_cyclic_one (hp : p ≥ 7) {y : K} (h : Root y) : ¬ threshold 1 y := by
  obtain ⟨⟨a0,a1⟩,_,_,ah⟩ := root_reg hp h
  rintro (e|e|e)
  · apply a1; linear_combination e
  · apply ah; linear_combination -e
  · apply a0; linear_combination e

theorem classify_one (hp : p ≥ 7) (z : Z p) :
    Dead 1 z ↔ Chart z ∧ z = H3 z.2.1 := by
  rcases z with ⟨x,y,u,v⟩
  constructor
  · rintro ⟨⟨rfl,hy⟩,hb,hf⟩
    refine ⟨⟨rfl,hy⟩,?_⟩
    rcases back_cases hp 1 y u v hy hb with e|e|e
    · exact e
    · rw [e] at hf
      obtain ⟨r,t⟩ := (fwd_Jp hp 1 y hy).mp hf
      exact (no_cyclic_one hp r t).elim
    · rw [e] at hf
      obtain ⟨r,t⟩ := (fwd_Jm hp 1 y hy).mp hf
      have r' : Root (1-y) := by unfold Root at *; linear_combination r
      exact (no_cyclic_one hp r' t).elim
  · rintro ⟨hz,e⟩
    refine ⟨hz,?_⟩
    rw [e]
    refine ⟨backH hp _ _,?_⟩
    simp only [Fwd,H3_A hp,H3_B hp,H3_C hp,bits_hit]
    refine ⟨Or.inl ?_,Or.inr (Or.inl ?_),Or.inr (Or.inr ?_)⟩ <;> ring

theorem no_root (hp : p ≥ 7) (hm : p % 3 = 2) (y : K) : ¬ Root y := by
  intro h
  obtain ⟨⟨h0,_⟩,hn,_,_⟩ := root_reg hp h
  have cube : (-y)^3 = 1 := by unfold Root at h; linear_combination -(y+1)*h
  have e := ZMod.pow_card (-y)
  conv_lhs at e => arg 2; rw [show p = 3*(p/3)+2 by omega]
  rw [pow_add,pow_mul,cube,one_pow,one_mul] at e
  apply hn
  apply mul_left_cancel₀ h0
  linear_combination e

theorem empty_mod (hp : p ≥ 7) (hm : p%3 = 2) {k : K} (hk : k ≠ 1) (z : Z p) :
    ¬ Dead k z := fun h => no_root hp hm _ ((classify hp hk z).mp h).2.1

theorem no_cyclic_two (hp : p ≥ 7) {y : K} (h : Root y) : ¬ threshold 2 y := by
  obtain ⟨⟨a0,a1⟩,an,_,_⟩ := root_reg hp h
  rintro (e|e|e)
  · apply an; linear_combination e
  · apply a0; apply mul_left_cancel₀ (small hp).1; linear_combination -e
  · apply a1; linear_combination e

local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_coords : H3 (3 : ZMod 7) = (1,3,1,2) ∧ H3 (5 : ZMod 7) = (1,5,5,6) := by
  decide +kernel

theorem two_only (hp : p ≥ 7) (z : Z p) (hd : Dead 2 z) :
    p = 7 ∧ (z = (1,3,1,2) ∨ z = (1,5,5,6)) := by
  have hk : (2:K) ≠ 1 := by intro e; apply one_ne_zero (α:=K); linear_combination e
  obtain ⟨_,r,h⟩ := (classify hp hk z).mp hd
  rcases h with ⟨e,t⟩|⟨_,t⟩|⟨_,t⟩
  · have se : (7:K) = 0 := by unfold center at t; linear_combination t
    have dv : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using se)
    have ep : p = 7 := le_antisymm (Nat.le_of_dvd (by decide) dv) hp
    refine ⟨ep,?_⟩
    subst p
    have split : (z.2.1-3)*(z.2.1-5)=0 := by
      unfold Root at r
      linear_combination r+(2-z.2.1)*se
    rcases mul_eq_zero.mp split with a1|a2
    · rw [e,sub_eq_zero.mp a1]; exact Or.inl seven_coords.1
    · rw [e,sub_eq_zero.mp a2]; exact Or.inr seven_coords.2
  · exact (no_cyclic_two hp r t).elim
  · exact (no_cyclic_two hp (y:=1-z.2.1) (by unfold Root at *; linear_combination r) t).elim

theorem two_seven : Dead (p:=7) 2 (1,3,1,2) ∧ Dead (p:=7) 2 (1,5,5,6) := by
  simp only [Dead,Chart,Legal,Back,Fwd]
  decide +kernel

theorem two_iff (hp : p ≥ 7) : (∃ z : Z p, Dead 2 z) ↔ p = 7 := by
  constructor
  · rintro ⟨z,h⟩; exact (two_only hp z h).1
  · rintro rfl; exact ⟨(1,3,1,2),two_seven.1⟩

end Echo
