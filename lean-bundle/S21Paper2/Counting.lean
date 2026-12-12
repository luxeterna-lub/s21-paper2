module
public import S21Paper2.Masks
public import S21Paper2.Classes
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def points (f : K → Z p) := (regular p).image f
def ambiguous (z : Z p) := Chart z ∧ ∃ w, Chart w ∧ z ≠ w ∧ StageB z w

theorem inject_line {f : K → Z p} (e : ∀ y, (f y).2.1 = y) : Function.Injective f := by
  intro x y h
  exact (e x).symm.trans ((congrArg (fun s : Z p => s.2.1) h).trans (e y))

theorem line_size (hp : p ≥ 7) (f : K → Z p) (e : ∀ y, (f y).2.1 = y) :
    (points f).card = p-5 := by
  rw [points,Finset.card_image_of_injective _ (inject_line e),reg_card hp]

theorem disjoint_marks (hp : p ≥ 7) {f g : K → Z p} {m n : Mask} (ne : m ≠ n)
    (hf : ∀ {x : K}, Reg x → openings 1 (f x) a = m)
    (hg : ∀ {x : K}, Reg x → openings 1 (g x) a = n) :
    Disjoint (points f) (points g) := by
  rw [Finset.disjoint_left]
  intro z hz hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hw
  apply ne
  rw [← hf ((mem_reg hp _).mp hx),← hg ((mem_reg hp _).mp hy),e]

def terminal (p : ℕ) [Fact p.Prime] : Finset (Z p) :=
  (points H3 ∪ points Jp) ∪ points Jm

theorem terminal_count (hp : p ≥ 7) : (terminal p).card = 3*(p-5) := by
  have ep : Disjoint (points (p:=p) H3) (points Jp) :=
    disjoint_marks hp (by decide : m1 ≠ m2) (mark_H3 hp 1) (mark_Jp hp 1)
  have em : Disjoint (points (p:=p) H3) (points Jm) :=
    disjoint_marks hp (by decide : m1 ≠ m4) (mark_H3 hp 1) (mark_Jm hp 1)
  have pm : Disjoint (points (p:=p) Jp) (points Jm) :=
    disjoint_marks hp (by decide : m2 ≠ m4) (mark_Jp hp 1) (mark_Jm hp 1)
  rw [terminal,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨em,pm⟩),
      Finset.card_union_of_disjoint ep,line_size hp H3 (fun _ => rfl),
      line_size hp Jp (fun _ => rfl),line_size hp Jm (fun _ => rfl)]
  omega

theorem ambiguous_fixed (hp : p ≥ 7) {f : K → Z p} {sig : W → Reply}
    (hf : Fixed f sig) (e : ∀ y, (f y).2.1 = y) (legal : ∀ y, Reg y → Chart (f y))
    {z : Z p} (hz : z ∈ points f) : ambiguous z := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have rx := (mem_reg hp x).mp hx
  have more : 1 < (regular p).card := by rw [reg_card hp]; omega
  obtain ⟨y,hy,hne⟩ := Finset.exists_mem_ne more x
  have ry := (mem_reg hp y).mp hy
  exact ⟨legal x rx,f y,legal y ry,fun h => hne ((inject_line e h).symm),sameB hf rx ry⟩

theorem terminal_ambiguous (hp : p ≥ 7) {z : Z p} (hz : z ∈ terminal p) : ambiguous z := by
  simp only [terminal,Finset.mem_union] at hz
  rcases hz with (h|h)|h
  · exact ambiguous_fixed hp (testH3 hp) (fun _ => rfl) (fun _ r => ⟨rfl,r.1⟩) h
  · exact ambiguous_fixed hp (testJp hp) (fun _ => rfl) (fun _ r => ⟨rfl,r.1⟩) h
  · exact ambiguous_fixed hp (testJm hp) (fun _ => rfl) (fun _ r => ⟨rfl,r.1⟩) h

def legalParams (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := Finset.univ \ {0,1}

theorem one_card (hp : p ≥ 7) :
    ((legalParams p).image H3).card = p-2 ∧
    (∀ z : Z p, z ∈ (legalParams p).image H3 ↔ Dead 1 z) := by
  constructor
  · rw [Finset.card_image_of_injective _ (inject_line (f:=H3) (fun _ => rfl)),
        legalParams,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ZMod.card]
    simp
  · intro z
    rw [classify_one hp,Finset.mem_image]
    simp only [legalParams,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,
      Finset.mem_singleton,true_and,not_or]
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨⟨rfl,hy⟩,rfl⟩
    · rintro ⟨h,e⟩; exact ⟨_,h.2,e.symm⟩

end Echo
