module
public import S21Paper2.Fiber
@[expose] public section
namespace Echo
open D W
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local instance prime61 : Fact (Nat.Prime 61) := ⟨by decide⟩
local notation "K" => ZMod 61
def first61 : Z 61 := (1,20,24,18)
def second61 : Z 61 := (1,50,13,60)


theorem block0 (y u v : K) :
    (step 1 c (step 1 a (1,y,u,v))) = (u,2*u + 2*v + y - 1,-2*u - v - y,u + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block1 (y u v : K) :
    (step 1 a (step 1 b (u,2*u + 2*v + y - 1,-2*u - v - y,u + 1))) = (-2*u - y - 1,-u - y,1 - v,-2*u - v - y - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block2 (y u v : K) :
    (step 1 b (step 1 c (-2*u - y - 1,-u - y,1 - v,-2*u - v - y - 1))) = (1,-2*u - 2*v - y,3*u + 2*v + 2*y,v) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block3 (y u v : K) :
    (step 1 A (1,-2*u - 2*v - y,3*u + 2*v + 2*y,v)) = (-3*u - v - 2*y - 1,-5*u - 4*v - 3*y - 1,3*u + 2*v + 2*y + 1,v - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block4 (y u v : K) :
    (step 1 C (step 1 A (1,y,u,v))) = (-u + v - y - 1,-u - v - y,y,v - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block5 (y u v : K) :
    (step 1 c (step 1 B (-u + v - y - 1,-u - v - y,y,v - 1))) = (-u - 1,-u - v,u + v + y,-v) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block6 (y u v : K) :
    (step 1 b (step 1 a (-u - 1,-u - v,u + v + y,-v))) = (v,u + 2*y,u - v + 1,-u + 2*v - y - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block7 (y u v : K) :
    (step 1 a (step 1 c (v,u + 2*y,u - v + 1,-u + 2*v - y - 1))) = (u - 3*v + 2,u - v + 1,-2*u + 2*v - y - 2,-v - y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block8 (y u v : K) :
    (step 1 A (step 1 b (u - 3*v + 2,u - v + 1,-2*u + 2*v - y - 2,-v - y + 1))) = (3*u - 3*v + 2*y + 3,1 - 2*y,-u - 1,u - v + y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block9 (y u v : K) :
    (step 1 A (step 1 C (1,y,u,v))) = (v - 1,-2*u - v - y - 1,1,u + v + y - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block10 (y u v : K) :
    (step 1 C (step 1 B (v - 1,-2*u - v - y - 1,1,u + v + y - 1))) = (y - 2,2*u + v + y,-u - y,-u - v - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block11 (y u v : K) :
    (step 1 B (step 1 A (y - 2,2*u + v + y,-u - y,-u - v - 1))) = (2*u + 3,2*u + y + 2,-u - 2,2*u + v + 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block12 (y u v : K) :
    (step 1 C (step 1 B (2*u + 3,2*u + y + 2,-u - 2,2*u + v + 2))) = (4*u + 2*v + y + 3,-u - y,1 - v,2*u + v + y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block13 (y u v : K) :
    (step 1 A (step 1 A (4*u + 2*v + y + 3,-u - y,1 - v,2*u + v + y + 1))) = (-4*u - 2*v - y - 3,-7*u - 2*v - 3*y - 5,2*u + v + y + 1,1 - v) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block14 (y u v : K) :
    (step 1 B (-4*u - 2*v - y - 3,-7*u - 2*v - 3*y - 5,2*u + v + y + 1,1 - v)) = (-7*u - 3*v - 3*y - 4,-6*u - 2*v - 2*y - 5,2*u + v + y + 1,-3*u - v - 2*y - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block15 (y u v : K) :
    (step 1 B (step 1 A (1,-2*u - 2*v - y,3*u + 2*v + 2*y,v))) = (-5*u - 3*v - 3*y - 2,-6*u - 4*v - 4*y - 1,3*u + 2*v + 2*y + 1,-2*u - 2*v - y - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block16 (y u v : K) :
    (step 1 a (step 1 b (1,y,u,v))) = (2*u + y,2*u + v + y,-u - y,u - v + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block17 (y u v : K) :
    (step 1 B (step 1 c (2*u + y,2*u + v + y,-u - y,u - v + 1))) = (2*u - v - y + 2,2*u + v,-2*u - 1,u - v - y + 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block18 (y u v : K) :
    (step 1 A (step 1 C (2*u - v - y + 2,2*u + v,-2*u - 1,u - v - y + 2))) = (-u,-u + v + 2*y - 2,2*u - v - y + 2,-u + v - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block19 (y u v : K) :
    (step 1 B (step 1 A (-u,-u + v + 2*y - 2,2*u - v - y + 2,-u + v - 1))) = (-2*u + 3*v + 3*y - 5,-3*u + 2*v + 2*y - 4,u - v - y + 2,v + 2*y - 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block20 (y u v : K) :
    (step 1 A (step 1 B (-u + v - y - 1,-u - v - y,y,v - 1))) = (u - v + 1,1 - 2*y,-u - 1,u - v + y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block21 (y u v : K) :
    (step 1 C (step 1 B (u - v + 1,1 - 2*y,-u - 1,u - v + y + 1))) = (u - v + 2,u + 2*y,-y,1 - y) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block22 (y u v : K) :
    (step 1 B (step 1 C (u - v + 2,u + 2*y,-y,1 - y))) = (-u,-u - v - y + 1,u + y,-u + v + y - 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block23 (y u v : K) :
    (step 1 B (step 1 A (u - v + 2,u + 2*y,-y,1 - y))) = (-u + 2*v + 2*y - 3,-u + v + 2*y - 2,u - v - y + 2,v + 2*y - 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block24 (y u v : K) :
    (step 1 C (step 1 C (-u + 2*v + 2*y - 3,-u + v + 2*y - 2,u - v - y + 2,v + 2*y - 2))) = (2*v + 2*y - 3,u - v - 2*y + 2,-u - y,v + 2*y - 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block25 (y u v : K) :
    (step 1 A (2*v + 2*y - 3,u - v - 2*y + 2,-u - y,v + 2*y - 2)) = (u - v + y + 1,2*u - 3*v - 3*y + 5,-u + 2*v + y - 3,1 - v) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block26 (y u v : K) :
    (step 1 B (step 1 B (-u + v - y - 1,-u - v - y,y,v - 1))) = (-u - v - 2*y,-u + v - 2*y - 1,y,-v - y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block27 (y u v : K) :
    (step 1 C (step 1 A (-u - v - 2*y,-u + v - 2*y - 1,y,-v - y + 1))) = (2*u - v + 2*y + 2,u + 2*y,-u + v - 2*y - 1,u + y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block28 (y u v : K) :
    (step 1 A (step 1 C (2*u - v + 2*y + 2,u + 2*y,-u + v - 2*y - 1,u + y + 1))) = (-u + v - y - 1,-2*u - v - y - 1,2*u - v + 2*y + 2,-u + 2*v - y - 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block29 (y u v : K) :
    (step 1 C (step 1 B (-u + v - y - 1,-2*u - v - y - 1,2*u - v + 2*y + 2,-u + 2*v - y - 2))) = (-3*u + 2*v - 2*y - 4,2*v - y - 1,1 - v,-2*u - y - 2) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block30 (y u v : K) :
    (step 1 B (step 1 A (-3*u + 2*v - 2*y - 4,2*v - y - 1,1 - v,-2*u - y - 2))) = (4*u - v + 2*y + 4,3*u + 2*y + 2,-3*u + v - 2*y - 3,3*u + y + 3) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block31 (y u v : K) :
    (step 1 B (step 1 C (u - v + 1,1 - 2*y,-u - 1,u - v + y + 1))) = (2*u + 2*y + 1,2*u + 3*y,-u - 2*y,v) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block32 (y u v : K) :
    (step 1 C (step 1 A (2*u + 2*y + 1,2*u + 3*y,-u - 2*y,v))) = (-3*u + v - 3*y - 1,-u - v - y,2*u + 3*y,-2*u + v - 2*y - 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block33 (y u v : K) :
    (step 1 B (step 1 B (-3*u + v - 3*y - 1,-u - v - y,2*u + 3*y,-2*u + v - 2*y - 1))) = (-3*u - v - 4*y,-5*u + v - 6*y - 1,2*u + 3*y,-v - y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

theorem block34 (y u v : K) :
    (step 1 A (-3*u - v - 4*y,-5*u + v - 6*y - 1,2*u + 3*y,-v - y + 1)) = (u + 1,-4*u + 2*v - 5*y - 1,-u - v - y,3*u + 3*y + 1) := by
  simp only [step,Prod.mk.injEq]
  (repeat' constructor) <;> ring

def cert0 (z : Z 61) := ask 1 z [acb,acb,ABC] = (7,m2) ∧
    ask 1 z [ACB,cab,cab,ABC] = (10,m1) ∧
    ask 1 z [CAB,CAB,BCA,ABC] = (11,m2)

theorem witness0 : cert0 first61 := by
  unfold cert0
  decide +kernel

theorem unique0 (z : Z 61) (hz : Chart z) (h : cert0 z) : z = first61 := by
  rcases z with ⟨x,y,u,v⟩
  obtain ⟨rfl,_⟩ : x = 1 ∧ Legal y := hz
  obtain ⟨r0,r1,r2⟩ := h
  have hp : (61:K) = 0 := by decide
  have g0 := (exact_fiber 1 (1,y,u,v) [a,c,b,a,c,b] [B,C] A m2 (by decide)).mp r0
  have b0 := (mask_exact _ _).mp g0.2
  have h1 : -2*u - 3*v - y = 0 := by
    have eq := b0.2.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block0,block1,block2,block3] at eq
    dsimp only at eq
    linear_combination eq
  have g1 := (exact_fiber 1 (1,y,u,v) [A,C,B,c,a,b,c,a,b] [B,C] A m1 (by decide)).mp r1
  have b1 := (mask_exact _ _).mp g1.2
  have h2 : 3*u - 3*v + 2*y + 3 = 0 := by
    have eq := b1.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block4,block5,block6,block7,block8] at eq
    dsimp only at eq
    linear_combination eq
  have g2 := (exact_fiber 1 (1,y,u,v) [C,A,B,C,A,B,B,C,A,A] [C] B m2 (by decide)).mp r2
  have b2 := (mask_exact _ _).mp g2.2
  have h3 : u + v + y - 1 = 0 := by
    have eq := b2.2.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block9,block10,block11,block12,block13,block14] at eq
    dsimp only at eq
    linear_combination eq
  simp only [first61,Prod.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · linear_combination (27)*h1 + (26)*h2 + (-24)*h3 + (3*v - 2)*hp
  · linear_combination (8)*h1 + (9)*h2 + (-10)*h3 + (v - 1)*hp
  · linear_combination (26)*h1 + (26)*h2 + (-26)*h3 + (3*v - 2)*hp

def cert1 (z : Z 61) := ask 1 z [acb,acb,ABC] = (8,m2) ∧
    ask 1 z [ACB,cab,cab,ABC] = (10,m2) ∧
    ask 1 z [CAB,CAB,BCA,ABC] = (10,m4)

theorem witness1 : cert1 second61 := by
  unfold cert1
  decide +kernel

theorem unique1 (z : Z 61) (hz : Chart z) (h : cert1 z) : z = second61 := by
  rcases z with ⟨x,y,u,v⟩
  obtain ⟨rfl,_⟩ : x = 1 ∧ Legal y := hz
  obtain ⟨r0,r1,r2⟩ := h
  have hp : (61:K) = 0 := by decide
  have g0 := (exact_fiber 1 (1,y,u,v) [a,c,b,a,c,b,A] [C] B m2 (by decide)).mp r0
  have b0 := (mask_exact _ _).mp g0.2
  have h1 : -u - v - y + 1 = 0 := by
    have eq := b0.2.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block0,block1,block2,block15] at eq
    dsimp only at eq
    linear_combination eq
  have g1 := (exact_fiber 1 (1,y,u,v) [A,C,B,c,a,b,c,a,b] [B,C] A m2 (by decide)).mp r1
  have b1 := (mask_exact _ _).mp g1.2
  have h2 : -3*u + 3*v - 4*y - 2 = 0 := by
    have eq := b1.2.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block4,block5,block6,block7,block8] at eq
    dsimp only at eq
    linear_combination eq
  have g2 := (exact_fiber 1 (1,y,u,v) [C,A,B,C,A,B,B,C,A] [B,C] A m4 (by decide)).mp r2
  have b2 := (mask_exact _ _).mp g2.2
  have h3 : 7*u + 2*v + 3*y + 5 = 0 := by
    have eq := b2.2.2.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block9,block10,block11,block12,block13] at eq
    dsimp only at eq
    linear_combination eq
  simp only [second61,Prod.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · linear_combination (18)*h1 + (-17)*h2 + (4)*h3 + (-u + v - y - 2)*hp
  · linear_combination (9)*h1 + (-21)*h2 + (-25)*h3 + (2*u + 2*v + 1)*hp
  · linear_combination (-28)*h1 + (-23)*h2 + (21)*h3 + (-4*u - 3*y - 3)*hp

def cert2 (z : Z 61) := ask 1 z [bac,BCA,ABC] = (8,m7) ∧
    ask 1 z [acb,acb,ABC] = (7,m2)

theorem witness2 : cert2 first61 := by
  unfold cert2
  decide +kernel

theorem unique2 (z : Z 61) (hz : Chart z) (h : cert2 z) : z = first61 := by
  rcases z with ⟨x,y,u,v⟩
  obtain ⟨rfl,_⟩ : x = 1 ∧ Legal y := hz
  obtain ⟨r0,r1⟩ := h
  have hp : (61:K) = 0 := by decide
  have g0 := (exact_fiber 1 (1,y,u,v) [b,a,c,B,C,A,A] [C] B m7 (by decide)).mp r0
  have b0 := (mask_exact _ _).mp g0.2
  have h1 : -2*u + 3*v + 3*y - 5 = 0 := by
    have eq := b0.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block16,block17,block18,block19] at eq
    dsimp only at eq
    linear_combination eq
  have h2 : -u - v - y + 1 = 0 := by
    have eq := b0.2.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block16,block17,block18,block19] at eq
    dsimp only at eq
    linear_combination eq
  have g1 := (exact_fiber 1 (1,y,u,v) [a,c,b,a,c,b] [B,C] A m2 (by decide)).mp r1
  have b1 := (mask_exact _ _).mp g1.2
  have h3 : -2*u - 3*v - y = 0 := by
    have eq := b1.2.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block0,block1,block2,block3] at eq
    dsimp only at eq
    linear_combination eq
  simp only [first61,Prod.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · linear_combination (-6)*h1 + (11)*h2 + (-30)*h3 + (-u - v - 1)*hp
  · linear_combination (12)*h1 + (-25)*h2 + (-v - y + 1)*hp
  · linear_combination (-6)*h1 + (13)*h2 + (30)*h3 + (u + 2*v + y - 1)*hp

def cert3 (z : Z 61) := ask 1 z [ACB,ABC,CBA] = (8,m4) ∧
    ask 1 z [ACB,ABC,ABC,CAB] = (11,m4) ∧
    ask 1 z [ACB,BAC,CAB,CAB] = (12,m1)

theorem witness3 : cert3 first61 := by
  unfold cert3
  decide +kernel

theorem unique3 (z : Z 61) (hz : Chart z) (h : cert3 z) : z = first61 := by
  rcases z with ⟨x,y,u,v⟩
  obtain ⟨rfl,_⟩ : x = 1 ∧ Legal y := hz
  obtain ⟨r0,r1,r2⟩ := h
  have hp : (61:K) = 0 := by decide
  have g0 := (exact_fiber 1 (1,y,u,v) [A,C,B,A,B,C,C] [A] B m4 (by decide)).mp r0
  have b0 := (mask_exact _ _).mp g0.2
  have h1 : u + v + y - 1 = 0 := by
    have eq := b0.2.2.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block4,block20,block21,block22] at eq
    dsimp only at eq
    linear_combination eq
  have g1 := (exact_fiber 1 (1,y,u,v) [A,C,B,A,B,C,A,B,C,C] [B] A m4 (by decide)).mp r1
  have b1 := (mask_exact _ _).mp g1.2
  have h2 : -2*u + 3*v + 3*y - 5 = 0 := by
    have eq := b1.2.2.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block4,block20,block21,block23,block24,block25] at eq
    dsimp only at eq
    linear_combination eq
  have g2 := (exact_fiber 1 (1,y,u,v) [A,C,B,B,A,C,C,A,B,C,A] [] B m1 (by decide)).mp r2
  have b2 := (mask_exact _ _).mp g2.2
  have h3 : 4*u - v + 2*y + 4 = 0 := by
    have eq := b2.1.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block4,block26,block27,block28,block29,block30] at eq
    dsimp only at eq
    linear_combination eq
  simp only [first61,Prod.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · linear_combination (-21)*h1 + (-20)*h2 + (-20)*h3 + (u + v + 2*y - 1)*hp
  · linear_combination (25)*h1 + (12)*h2 + (-v - y + 1)*hp
  · linear_combination (-3)*h1 + (8)*h2 + (20)*h3 + (-u - y - 1)*hp

def cert4 (z : Z 61) := ask 1 z [ACB,ABC,CBA] = (8,m4) ∧
    ask 1 z [ACB,ACB,ACB,BAC] = (11,m4) ∧
    ask 1 z [CAB,CAB,BCA,ABC] = (10,m4)

theorem witness4 : cert4 second61 := by
  unfold cert4
  decide +kernel

theorem unique4 (z : Z 61) (hz : Chart z) (h : cert4 z) : z = second61 := by
  rcases z with ⟨x,y,u,v⟩
  obtain ⟨rfl,_⟩ : x = 1 ∧ Legal y := hz
  obtain ⟨r0,r1,r2⟩ := h
  have hp : (61:K) = 0 := by decide
  have g0 := (exact_fiber 1 (1,y,u,v) [A,C,B,A,B,C,C] [A] B m4 (by decide)).mp r0
  have b0 := (mask_exact _ _).mp g0.2
  have h1 : u + v + y - 1 = 0 := by
    have eq := b0.2.2.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block4,block20,block21,block22] at eq
    dsimp only at eq
    linear_combination eq
  have g1 := (exact_fiber 1 (1,y,u,v) [A,C,B,A,C,B,A,C,B,B] [C] A m4 (by decide)).mp r1
  have b1 := (mask_exact _ _).mp g1.2
  have h2 : 4*u - 2*v + 5*y + 1 = 0 := by
    have eq := b1.2.2.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block4,block20,block31,block32,block33,block34] at eq
    dsimp only at eq
    linear_combination eq
  have g2 := (exact_fiber 1 (1,y,u,v) [C,A,B,C,A,B,B,C,A] [B,C] A m4 (by decide)).mp r2
  have b2 := (mask_exact _ _).mp g2.2
  have h3 : 7*u + 2*v + 3*y + 5 = 0 := by
    have eq := b2.2.2.mpr rfl
    dsimp only [advance,List.foldl_cons,List.foldl_nil] at eq
    rw [block9,block10,block11,block12,block13] at eq
    dsimp only at eq
    linear_combination eq
  simp only [second61,Prod.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · linear_combination (26)*h1 + (17)*h2 + (4)*h3 + (-2*u - 2*y - 1)*hp
  · linear_combination (-30)*h1 + (21)*h2 + (-25)*h3 + (2*u + 2*v + 1)*hp
  · linear_combination (5)*h1 + (23)*h2 + (21)*h3 + (-4*u - 3*y - 3)*hp

theorem transcript_limit : (1+4*(3*4))^3 < 61^2*(61-2) := by decide

end Echo
