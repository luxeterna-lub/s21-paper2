module
public import S21Paper2.Dead
public import S21Paper2.Orbit
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def openings (k : K) (z : Z p) (d : D) := mask (step k d z)

theorem mark_H3 (hp : p ≥ 7) (k : K) {x : K} (hx : Reg x) :
    openings k (H3 x) a = m1 := by
  exact get_front (w:=abc) (testH3 hp x hx abc [])

theorem separate_H3 (hp : p ≥ 7) {k x y : K} (hk : k ≠ 1)
    (hit : mask (step k A (H3 x)) ≠ clear)
    (same : openings k (H3 x) A = openings k (H3 y) A) : x = y := by
  have ⟨h2,h3,_⟩ := small hp
  unfold openings at same
  rw [H3_A hp,H3_A hp] at same
  rw [H3_A hp,bits_hit] at hit
  obtain ⟨r,s,t⟩ := zeros same
  rcases hit with e|e|e
  · exfalso; apply mul_ne_zero (mul_ne_zero h2 h3) (sub_ne_zero.mpr hk); linear_combination -e
  · apply mul_left_cancel₀ h2; apply mul_left_cancel₀ h2; linear_combination e - (s e)
  · apply mul_left_cancel₀ h2; apply mul_left_cancel₀ h2; linear_combination (t e) - e

theorem mark_Jp (hp : p ≥ 7) (k : K) {x : K} (hx : Reg x) :
    openings k (Jp x) a = m2 := by
  exact get_front (w:=abc) (testJp hp x hx abc [])

theorem separate_Jp (hp : p ≥ 7) {k x y : K} 
    (hit : mask (step k A (Jp x)) ≠ clear)
    (same : openings k (Jp x) A = openings k (Jp y) A) : x = y := by
  have ⟨h2,h3,_⟩ := small hp
  unfold openings at same
  rw [Jp_A hp,Jp_A hp] at same
  rw [Jp_A hp,bits_hit] at hit
  obtain ⟨r,s,t⟩ := zeros same
  rcases hit with e|e|e
  · linear_combination (r e) - e
  · apply mul_left_cancel₀ h2; linear_combination e - (s e)
  · linear_combination (t e) - e

theorem mark_Jm (hp : p ≥ 7) (k : K) {x : K} (hx : Reg x) :
    openings k (Jm x) a = m4 := by
  exact get_front (w:=abc) (testJm hp x hx abc [])

theorem separate_Jm (hp : p ≥ 7) {k x y : K} 
    (hit : mask (step k A (Jm x)) ≠ clear)
    (same : openings k (Jm x) A = openings k (Jm y) A) : x = y := by
  have ⟨h2,h3,_⟩ := small hp
  unfold openings at same
  rw [Jm_A hp,Jm_A hp] at same
  rw [Jm_A hp,bits_hit] at hit
  obtain ⟨r,s,t⟩ := zeros same
  rcases hit with e|e|e
  · linear_combination e - (r e)
  · linear_combination e - (s e)
  · apply mul_left_cancel₀ h2; linear_combination (t e) - e

theorem mask_injective (hp : p ≥ 7) {k : K} (hk : k ≠ 1) {z w : Z p}
    (hz : Dead k z) (hw : Dead k w) (same : openings k z = openings k w) : z = w := by
  obtain ⟨_,rz,hz'⟩ := (classify hp hk z).mp hz
  obtain ⟨_,rw',hw'⟩ := (classify hp hk w).mp hw
  have rx := root_reg hp rz
  have ry := root_reg hp rw'
  have m := congrFun same a
  have n := congrFun same A
  have h := hz.2.2.1
  rcases hz' with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rcases hw' with ⟨g,_⟩|⟨g,_⟩|⟨g,_⟩ <;>
    rw [e,g] at m n ⊢ <;> rw [e] at h
  · exact congrArg H3 (separate_H3 hp hk h n)
  · rw [mark_H3 hp k rx,mark_Jp hp k ry] at m; contradiction
  · rw [mark_H3 hp k rx,mark_Jm hp k ry] at m; contradiction
  · rw [mark_Jp hp k rx,mark_H3 hp k ry] at m; contradiction
  · exact congrArg Jp (separate_Jp hp h n)
  · rw [mark_Jp hp k rx,mark_Jm hp k ry] at m; contradiction
  · rw [mark_Jm hp k rx,mark_H3 hp k ry] at m; contradiction
  · rw [mark_Jm hp k rx,mark_Jp hp k ry] at m; contradiction
  · exact congrArg Jm (separate_Jm hp h n)

end Echo
