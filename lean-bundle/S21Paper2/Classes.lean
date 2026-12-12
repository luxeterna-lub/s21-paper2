module
public import S21Paper2.Signatures
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false
theorem first_pass {z : Z p} {w : W} (e : survives z w = true) :
    mask (step 1 (start w) z) = clear := by
  unfold survives at e
  exact get_front (of_decide_eq_true e)


theorem class_H1 (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z) :
    StageA z (H1 x) ↔ line H1 z := by
  rcases z with ⟨x0,y,u,v⟩
  obtain ⟨rfl,hy⟩ : x0 = 1 ∧ Legal y := hz
  have h3 := (small hp).2.1
  constructor
  · intro h
    have tA := get_front (show ask 1 (1,y,u,v) [ABC] = sigH1 ABC by
      rw [h.2 [ABC] (by simp [fw]), (testH1 hp x hx).1 ABC (by decide) []])
    change mask (step 1 A (1,y,u,v)) = m2 at tA
    simp only [mask,step,m2,Prod.mk.injEq] at tA
    have tB := get_front (show ask 1 (1,y,u,v) [BAC] = sigH1 BAC by
      rw [h.2 [BAC] (by simp [fw]), (testH1 hp x hx).1 BAC (by decide) []])
    change mask (step 1 B (1,y,u,v)) = m4 at tB
    simp only [mask,step,m4,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tB
    have tC := get_front (show ask 1 (1,y,u,v) [CAB] = sigH1 CAB by
      rw [h.2 [CAB] (by simp [fw]), (testH1 hp x hx).1 CAB (by decide) []])
    change mask (step 1 C (1,y,u,v)) = m1 at tC
    simp only [mask,step,m1,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tC
    have ta := first_pass (show survives (1,y,u,v) acb = true by
      rw [h.1 acb (by decide), (testH1 hp x hx).2 acb (by decide)]; rfl)
    change mask (step 1 a (1,y,u,v)) = clear at ta
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at ta
    have tb := first_pass (show survives (1,y,u,v) bac = true by
      rw [h.1 bac (by decide), (testH1 hp x hx).2 bac (by decide)]; rfl)
    change mask (step 1 b (1,y,u,v)) = clear at tb
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tb
    have tc := first_pass (show survives (1,y,u,v) cba = true by
      rw [h.1 cba (by decide), (testH1 hp x hx).2 cba (by decide)]; rfl)
    change mask (step 1 c (1,y,u,v)) = clear at tc
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tc
    refine ⟨⟨hy,?_,?_,?_⟩,?_⟩
    · intro ex; apply (of_decide_eq_false tb.2.2); linear_combination (-1)*(of_decide_eq_true tB.2.2) + (-1)*ex
    · intro ex; apply (of_decide_eq_false tc.1); linear_combination (1)*(of_decide_eq_true tA.2.1) + (1)*(of_decide_eq_true tB.2.2) + (-1)*ex
    · intro ex; apply (of_decide_eq_false ta.2.1); linear_combination (-1)*(of_decide_eq_true tA.2.1) + (1)*ex
    · simp only [H1,Prod.mk.injEq,true_and]
      constructor
      · linear_combination (1)*(of_decide_eq_true tA.2.1) + (1)*(of_decide_eq_true tB.2.2)
      · linear_combination (-1)*(of_decide_eq_true tA.2.1)
  · rintro ⟨hr,e⟩
    rw [e]
    exact sameA (testH1 hp) hr hx

theorem class_H2 (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z) :
    StageA z (H2 x) ↔ line H2 z := by
  rcases z with ⟨x0,y,u,v⟩
  obtain ⟨rfl,hy⟩ : x0 = 1 ∧ Legal y := hz
  have h3 := (small hp).2.1
  constructor
  · intro h
    have tA := get_front (show ask 1 (1,y,u,v) [ABC] = sigH2 ABC by
      rw [h.2 [ABC] (by simp [fw]), (testH2 hp x hx).1 ABC (by decide) []])
    change mask (step 1 A (1,y,u,v)) = m4 at tA
    simp only [mask,step,m4,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tA
    have tB := get_front (show ask 1 (1,y,u,v) [BAC] = sigH2 BAC by
      rw [h.2 [BAC] (by simp [fw]), (testH2 hp x hx).1 BAC (by decide) []])
    change mask (step 1 B (1,y,u,v)) = m1 at tB
    simp only [mask,step,m1,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tB
    have tC := get_front (show ask 1 (1,y,u,v) [CAB] = sigH2 CAB by
      rw [h.2 [CAB] (by simp [fw]), (testH2 hp x hx).1 CAB (by decide) []])
    change mask (step 1 C (1,y,u,v)) = m2 at tC
    simp only [mask,step,m2,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tC
    have ta := first_pass (show survives (1,y,u,v) abc = true by
      rw [h.1 abc (by decide), (testH2 hp x hx).2 abc (by decide)]; rfl)
    change mask (step 1 a (1,y,u,v)) = clear at ta
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at ta
    have tb := first_pass (show survives (1,y,u,v) bca = true by
      rw [h.1 bca (by decide), (testH2 hp x hx).2 bca (by decide)]; rfl)
    change mask (step 1 b (1,y,u,v)) = clear at tb
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tb
    have tc := first_pass (show survives (1,y,u,v) cab = true by
      rw [h.1 cab (by decide), (testH2 hp x hx).2 cab (by decide)]; rfl)
    change mask (step 1 c (1,y,u,v)) = clear at tc
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tc
    refine ⟨⟨hy,?_,?_,?_⟩,?_⟩
    · intro ex; apply (of_decide_eq_false tb.1); linear_combination (-1)*(of_decide_eq_true tB.1) + (1)*ex
    · intro ex; apply (of_decide_eq_false tc.2.1); linear_combination (1)*(of_decide_eq_true tA.2.2) + (1)*(of_decide_eq_true tB.1) + (1)*ex
    · intro ex; apply (of_decide_eq_false ta.2.2); linear_combination (-1)*(of_decide_eq_true tA.2.2) + (-1)*ex
    · simp only [H2,Prod.mk.injEq,true_and]
      constructor
      · linear_combination (1)*(of_decide_eq_true tA.2.2)
      · linear_combination (1)*(of_decide_eq_true tB.1)
  · rintro ⟨hr,e⟩
    rw [e]
    exact sameA (testH2 hp) hr hx

theorem class_H3 (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z) :
    StageB z (H3 x) ↔ line H3 z := by
  rcases z with ⟨x0,y,u,v⟩
  obtain ⟨rfl,hy⟩ : x0 = 1 ∧ Legal y := hz
  have h3 := (small hp).2.1
  constructor
  · intro h
    have tA := get_front (show ask 1 (1,y,u,v) [ABC] = sigH3 ABC by
      rw [h [ABC], testH3 hp x hx ABC []])
    change mask (step 1 A (1,y,u,v)) = m1 at tA
    simp only [mask,step,m1,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tA
    have tB := get_front (show ask 1 (1,y,u,v) [BAC] = sigH3 BAC by
      rw [h [BAC], testH3 hp x hx BAC []])
    change mask (step 1 B (1,y,u,v)) = m2 at tB
    simp only [mask,step,m2,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tB
    have tC := get_front (show ask 1 (1,y,u,v) [CAB] = sigH3 CAB by
      rw [h [CAB], testH3 hp x hx CAB []])
    change mask (step 1 C (1,y,u,v)) = m4 at tC
    simp only [mask,step,m4,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tC
    have ta := get_front (show ask 1 (1,y,u,v) [abc] = sigH3 abc by
      rw [h [abc], testH3 hp x hx abc []])
    change mask (step 1 a (1,y,u,v)) = m1 at ta
    simp only [mask,step,m1,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at ta
    have tb := get_front (show ask 1 (1,y,u,v) [bac] = sigH3 bac by
      rw [h [bac], testH3 hp x hx bac []])
    change mask (step 1 b (1,y,u,v)) = m2 at tb
    simp only [mask,step,m2,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tb
    have tc := get_front (show ask 1 (1,y,u,v) [cab] = sigH3 cab by
      rw [h [cab], testH3 hp x hx cab []])
    change mask (step 1 c (1,y,u,v)) = m4 at tc
    simp only [mask,step,m4,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tc
    refine ⟨⟨hy,?_,?_,?_⟩,?_⟩
    · intro ex; apply (of_decide_eq_false tB.1); apply mul_left_cancel₀ h3; rw [mul_zero]; linear_combination (1)*(of_decide_eq_true tA.1) + (-1)*(of_decide_eq_true tB.2.1) + (2)*ex
    · intro ex; apply (of_decide_eq_false tC.1); apply mul_left_cancel₀ h3; rw [mul_zero]; linear_combination (2)*(of_decide_eq_true tA.1) + (1)*(of_decide_eq_true tB.2.1) + (-2)*ex
    · intro ex; apply (of_decide_eq_false tA.2.1); apply mul_left_cancel₀ h3; rw [mul_zero]; linear_combination (-1)*(of_decide_eq_true tA.1) + (1)*(of_decide_eq_true tB.2.1) + (2)*ex
    · simp only [H3,Prod.mk.injEq,true_and]
      constructor
      · rw [eq_div_iff h3]; linear_combination (-2)*(of_decide_eq_true tA.1) + (-1)*(of_decide_eq_true tB.2.1)
      · rw [eq_div_iff h3]; linear_combination (1)*(of_decide_eq_true tA.1) + (-1)*(of_decide_eq_true tB.2.1)
  · rintro ⟨hr,e⟩
    rw [e]
    exact sameB (testH3 hp) hr hx

theorem class_Jp (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z) :
    StageB z (Jp x) ↔ line Jp z := by
  rcases z with ⟨x0,y,u,v⟩
  obtain ⟨rfl,hy⟩ : x0 = 1 ∧ Legal y := hz
  have h3 := (small hp).2.1
  constructor
  · intro h
    have tA := get_front (show ask 1 (1,y,u,v) [ABC] = sigJp ABC by
      rw [h [ABC], testJp hp x hx ABC []])
    change mask (step 1 A (1,y,u,v)) = clear at tA
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tA
    have tB := get_front (show ask 1 (1,y,u,v) [BAC] = sigJp BAC by
      rw [h [BAC], testJp hp x hx BAC []])
    change mask (step 1 B (1,y,u,v)) = clear at tB
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tB
    have tC := get_front (show ask 1 (1,y,u,v) [CAB] = sigJp CAB by
      rw [h [CAB], testJp hp x hx CAB []])
    change mask (step 1 C (1,y,u,v)) = clear at tC
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tC
    have ta := get_front (show ask 1 (1,y,u,v) [abc] = sigJp abc by
      rw [h [abc], testJp hp x hx abc []])
    change mask (step 1 a (1,y,u,v)) = m2 at ta
    simp only [mask,step,m2,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at ta
    have tb := get_front (show ask 1 (1,y,u,v) [bac] = sigJp bac by
      rw [h [bac], testJp hp x hx bac []])
    change mask (step 1 b (1,y,u,v)) = m4 at tb
    simp only [mask,step,m4,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tb
    have tc := get_front (show ask 1 (1,y,u,v) [cab] = sigJp cab by
      rw [h [cab], testJp hp x hx cab []])
    change mask (step 1 c (1,y,u,v)) = m1 at tc
    simp only [mask,step,m1,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tc
    refine ⟨⟨hy,?_,?_,?_⟩,?_⟩
    · intro ex; apply (of_decide_eq_false tB.2.2); linear_combination (-1)*(of_decide_eq_true tb.2.2) + (-1)*ex
    · intro ex; apply (of_decide_eq_false tC.1); linear_combination (1)*(of_decide_eq_true ta.2.1) + (1)*(of_decide_eq_true tb.2.2) + (-1)*ex
    · intro ex; apply (of_decide_eq_false tA.2.1); linear_combination (-1)*(of_decide_eq_true ta.2.1) + (1)*ex
    · simp only [Jp,Prod.mk.injEq,true_and]
      constructor
      · linear_combination (-1)*(of_decide_eq_true ta.2.1) + (-1)*(of_decide_eq_true tb.2.2)
      · linear_combination (1)*(of_decide_eq_true ta.2.1)
  · rintro ⟨hr,e⟩
    rw [e]
    exact sameB (testJp hp) hr hx

theorem class_Jm (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z) :
    StageB z (Jm x) ↔ line Jm z := by
  rcases z with ⟨x0,y,u,v⟩
  obtain ⟨rfl,hy⟩ : x0 = 1 ∧ Legal y := hz
  have h3 := (small hp).2.1
  constructor
  · intro h
    have tA := get_front (show ask 1 (1,y,u,v) [ABC] = sigJm ABC by
      rw [h [ABC], testJm hp x hx ABC []])
    change mask (step 1 A (1,y,u,v)) = clear at tA
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tA
    have tB := get_front (show ask 1 (1,y,u,v) [BAC] = sigJm BAC by
      rw [h [BAC], testJm hp x hx BAC []])
    change mask (step 1 B (1,y,u,v)) = clear at tB
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tB
    have tC := get_front (show ask 1 (1,y,u,v) [CAB] = sigJm CAB by
      rw [h [CAB], testJm hp x hx CAB []])
    change mask (step 1 C (1,y,u,v)) = clear at tC
    simp only [mask,step,clear,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tC
    have ta := get_front (show ask 1 (1,y,u,v) [abc] = sigJm abc by
      rw [h [abc], testJm hp x hx abc []])
    change mask (step 1 a (1,y,u,v)) = m4 at ta
    simp only [mask,step,m4,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at ta
    have tb := get_front (show ask 1 (1,y,u,v) [bac] = sigJm bac by
      rw [h [bac], testJm hp x hx bac []])
    change mask (step 1 b (1,y,u,v)) = m1 at tb
    simp only [mask,step,m1,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tb
    have tc := get_front (show ask 1 (1,y,u,v) [cab] = sigJm cab by
      rw [h [cab], testJm hp x hx cab []])
    change mask (step 1 c (1,y,u,v)) = m2 at tc
    simp only [mask,step,m2,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tc
    refine ⟨⟨hy,?_,?_,?_⟩,?_⟩
    · intro ex; apply (of_decide_eq_false tB.1); linear_combination (-1)*(of_decide_eq_true tb.1) + (1)*ex
    · intro ex; apply (of_decide_eq_false tC.2.1); linear_combination (1)*(of_decide_eq_true ta.2.2) + (1)*(of_decide_eq_true tb.1) + (1)*ex
    · intro ex; apply (of_decide_eq_false tA.2.2); linear_combination (-1)*(of_decide_eq_true ta.2.2) + (-1)*ex
    · simp only [Jm,Prod.mk.injEq,true_and]
      constructor
      · linear_combination (-1)*(of_decide_eq_true ta.2.2)
      · linear_combination (-1)*(of_decide_eq_true tb.1)
  · rintro ⟨hr,e⟩
    rw [e]
    exact sameB (testJm hp) hr hx
theorem classA_H3 (hp : p ≥ 7) {x : K} (hx : Reg x) {z : Z p} (hz : Chart z) :
    StageA z (H3 x) ↔ line H3 z := by
  rcases z with ⟨x0,y,u,v⟩
  obtain ⟨rfl,hy⟩ : x0 = 1 ∧ Legal y := hz
  have h3 := (small hp).2.1
  constructor
  · intro h
    have tA := get_front (show ask 1 (1,y,u,v) [ABC] = sigH3 ABC by
      rw [h.2 [ABC] (by simp [fw]), testH3 hp x hx ABC []])
    change mask (step 1 A (1,y,u,v)) = m1 at tA
    simp only [mask,step,m1,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tA
    have tB := get_front (show ask 1 (1,y,u,v) [BAC] = sigH3 BAC by
      rw [h.2 [BAC] (by simp [fw]), testH3 hp x hx BAC []])
    change mask (step 1 B (1,y,u,v)) = m2 at tB
    simp only [mask,step,m2,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tB
    have tC := get_front (show ask 1 (1,y,u,v) [CAB] = sigH3 CAB by
      rw [h.2 [CAB] (by simp [fw]), testH3 hp x hx CAB []])
    change mask (step 1 C (1,y,u,v)) = m4 at tC
    simp only [mask,step,m4,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] at tC
    refine ⟨⟨hy,?_,?_,?_⟩,?_⟩
    · intro ex; apply (of_decide_eq_false tB.1); apply mul_left_cancel₀ h3; rw [mul_zero]; linear_combination (1)*(of_decide_eq_true tA.1) + (-1)*(of_decide_eq_true tB.2.1) + (2)*ex
    · intro ex; apply (of_decide_eq_false tC.1); apply mul_left_cancel₀ h3; rw [mul_zero]; linear_combination (2)*(of_decide_eq_true tA.1) + (1)*(of_decide_eq_true tB.2.1) + (-2)*ex
    · intro ex; apply (of_decide_eq_false tA.2.1); apply mul_left_cancel₀ h3; rw [mul_zero]; linear_combination (-1)*(of_decide_eq_true tA.1) + (1)*(of_decide_eq_true tB.2.1) + (2)*ex
    · simp only [H3,Prod.mk.injEq,true_and]
      constructor
      · rw [eq_div_iff h3]; linear_combination (-2)*(of_decide_eq_true tA.1) + (-1)*(of_decide_eq_true tB.2.1)
      · rw [eq_div_iff h3]; linear_combination (1)*(of_decide_eq_true tA.1) + (-1)*(of_decide_eq_true tB.2.1)
  · rintro ⟨hr,e⟩
    rw [e]
    exact refines (sameB (testH3 hp) hr hx)


end Echo
