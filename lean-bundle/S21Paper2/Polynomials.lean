module
public import S21Paper2.Signatures
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
def Root (y : K) := y^2-y+1=0
def threshold (k y : K) := y=3-2*k ∨ 2*(1-y)=k ∨ y=k-1
def center (k : K) := 3*(k-1)^2+4=0
def Back (k : K) (z : Z p) := mask (step k a z) ≠ clear ∧
  mask (step k b z) ≠ clear ∧ mask (step k c z) ≠ clear
def Fwd (k : K) (z : Z p) := mask (step k A z) ≠ clear ∧
  mask (step k B z) ≠ clear ∧ mask (step k C z) ≠ clear
def Dead (k : K) (z : Z p) := Chart z ∧ Back k z ∧ Fwd k z

theorem back_cases (hp : p ≥ 7) (k y u v : K) (h : Legal y)
    (hb : Back k (1,y,u,v)) :
    (1,y,u,v) = H3 y ∨ (1,y,u,v) = Jp y ∨ (1,y,u,v) = Jm y := by
  have h3 := (small hp).2.1
  simp only [Back,hit_iff,step] at hb
  rcases hb with ⟨ha|ha|ha,hb|hb|hb,hc|hc|hc⟩
  · exfalso; apply one_ne_zero (α:=K); linear_combination (-1) * ha + (1) * hb + (1) * hc
  · exfalso; apply h.1; linear_combination (-1) * ha + (2) * hb + (1) * hc
  · left; simp only [H3,Prod.mk.injEq,true_and]
    constructor
    · rw [eq_div_iff h3]; linear_combination (1) * ha + (-1) * hc
    · rw [eq_div_iff h3]; linear_combination (-2) * ha + (-1) * hc
  · left; simp only [H3,Prod.mk.injEq,true_and]
    constructor
    · rw [eq_div_iff h3]; linear_combination (2) * ha + (1) * hb
    · rw [eq_div_iff h3]; linear_combination (-1) * ha + (1) * hb
  · left; simp only [H3,Prod.mk.injEq,true_and]
    constructor
    · rw [eq_div_iff h3]; linear_combination (2) * ha + (1) * hb
    · rw [eq_div_iff h3]; linear_combination (-1) * ha + (1) * hb
  · left; simp only [H3,Prod.mk.injEq,true_and]
    constructor
    · rw [eq_div_iff h3]; linear_combination (2) * ha + (1) * hb
    · rw [eq_div_iff h3]; linear_combination (-1) * ha + (1) * hb
  · exfalso; apply h.2; linear_combination (1) * ha + (-1) * hb + (-2) * hc
  · exfalso; apply one_ne_zero (α:=K); linear_combination (-1) * hb + (-1) * hc
  · left; simp only [H3,Prod.mk.injEq,true_and]
    constructor
    · rw [eq_div_iff h3]; linear_combination (1) * ha + (-1) * hc
    · rw [eq_div_iff h3]; linear_combination (-2) * ha + (-1) * hc
  · exfalso; apply h.1; linear_combination (1) * ha + (1) * hb
  · exfalso; apply h.1; linear_combination (1) * ha + (1) * hb
  · exfalso; apply h.1; linear_combination (1) * ha + (1) * hb
  · exfalso; apply h.1; linear_combination (2) * ha + (-1) * hb + (1) * hc
  · exfalso; apply h.2; linear_combination (1) * ha + (-1) * hb + (1) * hc
  · left; simp only [H3,Prod.mk.injEq,true_and]
    constructor
    · rw [eq_div_iff h3]; linear_combination (-1) * hb + (-2) * hc
    · rw [eq_div_iff h3]; linear_combination (2) * hb + (1) * hc
  · right; left; simp only [Jp,Prod.mk.injEq,true_and]
    constructor
    · linear_combination (-1) * ha + (-1) * hb
    · linear_combination (1) * ha
  · exfalso; apply one_ne_zero (α:=K); linear_combination (-1) * hb + (-1) * hc
  · exfalso; apply one_ne_zero (α:=K); linear_combination (-1) * ha + (-2) * hb + (1) * hc
  · exfalso; apply h.2; linear_combination (-1) * ha + (-1) * hc
  · right; right; simp only [Jm,Prod.mk.injEq,true_and]
    constructor
    · linear_combination (-1) * ha
    · linear_combination (-1) * hb
  · exfalso; apply h.2; linear_combination (-2) * ha + (-1) * hb + (1) * hc
  · exfalso; apply h.2; linear_combination (-1) * ha + (-1) * hc
  · exfalso; apply one_ne_zero (α:=K); linear_combination (-1) * ha + (1) * hb + (-2) * hc
  · left; simp only [H3,Prod.mk.injEq,true_and]
    constructor
    · rw [eq_div_iff h3]; linear_combination (-1) * hb + (-2) * hc
    · rw [eq_div_iff h3]; linear_combination (2) * hb + (1) * hc
  · exfalso; apply h.2; linear_combination (-1) * ha + (-1) * hc
  · exfalso; apply one_ne_zero (α:=K); linear_combination (-1) * hb + (-1) * hc
  · exfalso; apply h.1; linear_combination (-1) * ha + (-1) * hb + (1) * hc

theorem bits_hit (r s t : K) : bits r s t ≠ clear ↔ r=0 ∨ s=0 ∨ t=0 := by
  simp [bits,clear]; grind

theorem triple_bits (hp : p ≥ 7) (r s t : K) :
    bits (3*r) (3*s) (3*t) = bits r s t := by simp [bits,(small hp).2.1]

theorem H3_A (hp : p ≥ 7) (k y : K) :
    mask (step k A (H3 y)) = bits (6 - 6*k) (3*k + 4*y - 5) (3*k - 4*y - 1) := by
  have h3 := (small hp).2.1
  let z := step k A (H3 y)
  change bits z.1 (z.2.1-z.1) (-z.2.1) = _
  rw [← triple_bits hp]
  congr 1 <;> dsimp only [z,step,H3] <;> field_simp <;> ring

theorem H3_B (hp : p ≥ 7) (k y : K) :
    mask (step k B (H3 y)) = bits (3*k*y - 3*k - y + 5) (-6*k*y + 6*k + 6*y - 6) (3*k*y - 3*k - 5*y + 1) := by
  have h3 := (small hp).2.1
  let z := step k B (H3 y)
  change bits z.1 (z.2.1-z.1) (-z.2.1) = _
  rw [← triple_bits hp]
  congr 1 <;> dsimp only [z,step,H3] <;> field_simp <;> ring

theorem H3_C (hp : p ≥ 7) (k y : K) :
    mask (step k C (H3 y)) = bits (-3*k*y + y + 4) (-3*k*y + 5*y - 4) (6*k*y - 6*y) := by
  have h3 := (small hp).2.1
  let z := step k C (H3 y)
  change bits z.1 (z.2.1-z.1) (-z.2.1) = _
  rw [← triple_bits hp]
  congr 1 <;> dsimp only [z,step,H3] <;> field_simp <;> ring

theorem fwd_H3 (hp : p ≥ 7) (k y : K) (hy : Legal y) (hk : k ≠ 1) :
    Fwd k (H3 y) ↔ Root y ∧ center k := by
  have ⟨h2,h3,_⟩ := small hp
  simp only [Fwd,H3_A hp,H3_B hp,H3_C hp,bits_hit,Root,center]
  constructor
  · rintro ⟨ha,hb,hc⟩
    have hn := mul_ne_zero h2 h3
    have ha := ha.resolve_left (by intro e; apply mul_ne_zero hn (sub_ne_zero.mpr hk); linear_combination -e)
    have hb := hb.imp_right (fun h => h.resolve_left (by
      intro e; apply mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr hk)) (sub_ne_zero.mpr hy.2)
      linear_combination -e))
    have hc := hc.imp_right (fun h => h.resolve_right (by
      intro e; apply mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr hk)) hy.1
      linear_combination e))
    have root : y^2-y+1=0 := by
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y) * ha + (1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y) * hb + (y - 1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y - 1) * ha + (-1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y - 1) * ha + (-1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (1 - y) * ha + (1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (1 - y) * ha + (1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (-y) * hb + (1 - y) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (-y) * ha + (-1) * hc
    refine ⟨root,?_⟩
    apply mul_left_cancel₀ h3
    rw [mul_zero]
    rcases ha with ha|ha
    · linear_combination (3*k-4*y-1)*ha + 16*root
    · linear_combination (3*k+4*y-5)*ha + 16*root
  · rintro ⟨root,centerEq⟩
    have pair : (3*k+4*y-5)*(3*k-4*y-1)=0 := by linear_combination 3*centerEq - 16*root
    rcases mul_eq_zero.mp pair with ha|ha
    · refine ⟨?_,?_,?_⟩
      · right; left; exact ha
      · right; right; linear_combination (y - 1) * ha + (-4) * root
      · left; linear_combination (-y) * ha + (4) * root
    · refine ⟨?_,?_,?_⟩
      · right; right; exact ha
      · left; linear_combination (y - 1) * ha + (4) * root
      · right; left; linear_combination (-y) * ha + (-4) * root

theorem Jp_A (hp : p ≥ 7) (k y : K) :
    mask (step k A (Jp y)) = bits (-2*k - y + 3) (k + 2*y - 2) (k - y - 1) := by
  apply calc_mask <;> dsimp only [step,Jp] <;> ring

theorem Jp_B (hp : p ≥ 7) (k y : K) :
    mask (step k B (Jp y)) = bits (k*y - k - y + 2) (-2*k*y + 2*k + 3*y - 2) (k*y - k - 2*y) := by
  apply calc_mask <;> dsimp only [step,Jp] <;> ring

theorem Jp_C (hp : p ≥ 7) (k y : K) :
    mask (step k C (Jp y)) = bits (-k*y + 2) (-k*y + 2*y - 1) (2*k*y - 2*y - 1) := by
  apply calc_mask <;> dsimp only [step,Jp] <;> ring

theorem fwd_Jp (hp : p ≥ 7) (k y : K) (hy : Legal y)  :
    Fwd k (Jp y) ↔ Root y ∧ threshold k y := by
  have ⟨h2,h3,_⟩ := small hp
  simp only [Fwd,Jp_A hp,Jp_B hp,Jp_C hp,bits_hit,Root,threshold]
  constructor
  · rintro ⟨ha,hb,hc⟩
    have root : y^2-y+1=0 := by
      rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> rcases hc with hc|hc|hc
      · linear_combination (1 - 2*y) * ha + (y - 2) * hb + (y + 1) * hc
      · linear_combination (y) * hb + (y - 1) * hc
      · linear_combination (-y) * ha + (-1) * hc
      · linear_combination (1 - y) * ha + (1) * hb
      · linear_combination (1 - y) * ha + (1) * hb
      · linear_combination (1 - y) * ha + (1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (-y) * hb + (1 - y) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (1 - 2*y) * ha + (y - 2) * hb + (y + 1) * hc
      · linear_combination (-y) * ha + (-1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y) * ha + (1) * hc
      · linear_combination (y) * hb + (y - 1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y + 1) * ha + (1 - 2*y) * hb + (y - 2) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y) * ha + (1) * hc
      · linear_combination (y - 2) * ha + (y + 1) * hb + (1 - 2*y) * hc
      · linear_combination (y) * hb + (y - 1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y - 1) * ha + (-1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y - 1) * ha + (-1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y - 1) * ha + (-1) * hb
      · linear_combination (1 - y) * ha + (1) * hb
      · linear_combination (1 - y) * ha + (1) * hb
      · linear_combination (1 - y) * ha + (1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y - 2) * ha + (y + 1) * hb + (1 - 2*y) * hc
      · linear_combination (-y) * ha + (-1) * hc
      · linear_combination (y) * hb + (y - 1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (-y) * hb + (1 - y) * hc
      · linear_combination (-y) * ha + (-1) * hc
      · linear_combination (y + 1) * ha + (1 - 2*y) * hb + (y - 2) * hc
    refine ⟨root,?_⟩
    rcases ha with ha|ha|ha
    · left; linear_combination (-1) * ha
    · right; left; linear_combination (-1) * ha
    · right; right; linear_combination (-1) * ha
  · rintro ⟨root,ha|ha|ha⟩
    · have ha : -2*k - y + 3=0 := by linear_combination (-1) * ha
      refine ⟨?_,?_,?_⟩
      · left; exact ha
      · right; left; linear_combination (y - 1) * ha + (1) * root
      · right; right; linear_combination (-y) * ha + (-1) * root
    · have ha : k + 2*y - 2=0 := by linear_combination (-1) * ha
      refine ⟨?_,?_,?_⟩
      · right; left; exact ha
      · right; right; linear_combination (y - 1) * ha + (-2) * root
      · left; linear_combination (-y) * ha + (2) * root
    · have ha : k - y - 1=0 := by linear_combination (-1) * ha
      refine ⟨?_,?_,?_⟩
      · right; right; exact ha
      · left; linear_combination (y - 1) * ha + (1) * root
      · right; left; linear_combination (-y) * ha + (-1) * root

theorem Jm_A (hp : p ≥ 7) (k y : K) :
    mask (step k A (Jm y)) = bits (-2*k + y + 2) (k + y - 2) (k - 2*y) := by
  apply calc_mask <;> dsimp only [step,Jm] <;> ring

theorem Jm_B (hp : p ≥ 7) (k y : K) :
    mask (step k B (Jm y)) = bits (k*y - k + 2) (-2*k*y + 2*k + 2*y - 3) (k*y - k - 2*y + 1) := by
  apply calc_mask <;> dsimp only [step,Jm] <;> ring

theorem Jm_C (hp : p ≥ 7) (k y : K) :
    mask (step k C (Jm y)) = bits (-k*y + y + 1) (-k*y + 2*y - 2) (2*k*y - 3*y + 1) := by
  apply calc_mask <;> dsimp only [step,Jm] <;> ring

theorem fwd_Jm (hp : p ≥ 7) (k y : K) (hy : Legal y)  :
    Fwd k (Jm y) ↔ Root y ∧ threshold k (1-y) := by
  have ⟨h2,h3,_⟩ := small hp
  simp only [Fwd,Jm_A hp,Jm_B hp,Jm_C hp,bits_hit,Root,threshold]
  constructor
  · rintro ⟨ha,hb,hc⟩
    have root : y^2-y+1=0 := by
      rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> rcases hc with hc|hc|hc
      · linear_combination (2*y - 1) * ha + (2 - y) * hb + (-y - 1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y) * hb + (y - 1) * hc
      · linear_combination (y) * ha + (1) * hc
      · linear_combination (y - 1) * ha + (-1) * hb
      · linear_combination (y - 1) * ha + (-1) * hb
      · linear_combination (y - 1) * ha + (-1) * hb
      · linear_combination (-y) * hb + (1 - y) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (2*y - 1) * ha + (2 - y) * hb + (-y - 1) * hc
      · linear_combination (y) * ha + (1) * hc
      · linear_combination (y) * ha + (1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (y) * hb + (y - 1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (-y - 1) * ha + (2*y - 1) * hb + (2 - y) * hc
      · linear_combination (y) * ha + (1) * hc
      · linear_combination (2 - y) * ha + (-y - 1) * hb + (2*y - 1) * hc
      · linear_combination (-y) * hb + (1 - y) * hc
      · linear_combination (y - 1) * ha + (-1) * hb
      · linear_combination (y - 1) * ha + (-1) * hb
      · linear_combination (y - 1) * ha + (-1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (1 - y) * ha + (1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (1 - y) * ha + (1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (1 - y) * ha + (1) * hb
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (2 - y) * ha + (-y - 1) * hb + (2*y - 1) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (-y) * ha + (-1) * hc
      · linear_combination (-y) * hb + (1 - y) * hc
      · linear_combination (-y) * hb + (1 - y) * hc
      · apply mul_left_cancel₀ h2; rw [mul_zero]; linear_combination (-y) * ha + (-1) * hc
      · linear_combination (-y - 1) * ha + (2*y - 1) * hb + (2 - y) * hc
    refine ⟨root,?_⟩
    rcases ha with ha|ha|ha
    · left; linear_combination (-1) * ha
    · right; right; linear_combination (-1) * ha
    · right; left; linear_combination (-1) * ha
  · rintro ⟨root,ha|ha|ha⟩
    · have ha : -2*k + y + 2=0 := by linear_combination (-1) * ha
      refine ⟨?_,?_,?_⟩
      · left; exact ha
      · right; left; linear_combination (y - 1) * ha + (-1) * root
      · right; right; linear_combination (-y) * ha + (1) * root
    · have ha : k - 2*y=0 := by linear_combination (-1) * ha
      refine ⟨?_,?_,?_⟩
      · right; right; exact ha
      · left; linear_combination (y - 1) * ha + (2) * root
      · right; left; linear_combination (-y) * ha + (-2) * root
    · have ha : k + y - 2=0 := by linear_combination (-1) * ha
      refine ⟨?_,?_,?_⟩
      · right; left; exact ha
      · right; right; linear_combination (y - 1) * ha + (-1) * root
      · left; linear_combination (-y) * ha + (1) * root

end Echo
