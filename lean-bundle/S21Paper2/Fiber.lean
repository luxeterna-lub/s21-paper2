module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import S21Paper2.Core
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def scale (l : K) (z : Z p) : Z p := (l*z.1,l*z.2.1,l*z.2.2.1,l*z.2.2.2)

theorem step_scale (k l : K) (z : Z p) (d : D) :
    step k d (scale l z) = scale l (step k d z) := by
  rcases z with ⟨x,y,u,v⟩
  cases d <;> simp only [scale,step,Prod.mk.injEq] <;> constructor <;>
    first | ring1 | (repeat' constructor) <;> ring

theorem projective (k l : K) (hl : l ≠ 0) (z : Z p) (w : List D) :
    echo k (scale l z) w = echo k z w := by
  have inv (s : Z p) : mask (scale l s) = mask s := by
    simp [mask,scale,← mul_sub,hl]
  induction w generalizing z with
  | nil => rfl
  | cons d w ih => simp only [echo,step_scale,inv,ih]

def AllClear (k : K) (z : Z p) (w : List D) :=
  ∀ i : ℕ, 0 < i → i ≤ w.length → mask (advance k z (w.take i)) = clear

theorem survival (k : K) (z : Z p) (w : List D) : echo k z w = safe ↔ AllClear k z w := by
  induction w generalizing z with
  | nil => simp [AllClear,echo]; grind
  | cons d w ih =>
    rw [pass_cons,ih]
    constructor
    · rintro ⟨e,h⟩ (_|_|i) hi hj
      · omega
      · exact e
      · exact h (i+1) (by omega) (by simp at hj; omega)
    · intro h
      exact ⟨h 1 (by decide) (by simp),fun i hi hj => h (i+1) (by omega) (by simp [hj])⟩

theorem exact_fiber (k : K) (z : Z p) (u v : List D) (d : D) (m : Mask) (hm : m ≠ clear) :
    echo k z (u ++ d::v) = (u.length+1,m) ↔
      AllClear k z u ∧ mask (step k d (advance k z u)) = m := by
  rw [← survival]
  induction u generalizing z with
  | nil =>
    simp only [List.nil_append,List.length_nil,echo,true_and,advance,List.foldl_nil]
    split
    · rename_i h
      have bad (r : Reply) (hr : r = safe ∨ 0 < r.1) : shift 1 r ≠ (1,m) := by
        rcases hr with e|e
        · simp [e,shift,safe]
        · unfold shift; split <;> simp [safe]; omega
      have pos (s : Z p) (w : List D) : echo k s w = safe ∨ 0 < (echo k s w).1 := by
        cases w with
        | nil => exact .inl rfl
        | cons d' ds => simp only [echo,shift]; split_ifs <;> simp
      simp [bad _ (pos _ _),h,Ne.symm hm]
    · simp
  | cons d' u ih =>
    rw [List.cons_append,pass_cons]
    simp only [echo,List.length_cons]
    by_cases e : mask (step k d' z) = clear
    · simp only [e,ite_true,true_and]
      rw [← show echo k (step k d' z) (u ++ d::v) = (u.length+1,m) ↔
        echo k (step k d' z) u = safe ∧ mask (step k d (advance k z (d'::u))) = m from ih _]
      generalize echo k _ _ = r
      rcases r with ⟨i,b⟩
      unfold shift
      split
      · simp_all [safe]
      · simp [Nat.add_comm 1]
    · simp [e]

theorem mask_exact (z : Z p) (m : Mask) : mask z = m ↔
    (z.1 = 0 ↔ m.1 = true) ∧ (z.2.1-z.1 = 0 ↔ m.2.1 = true) ∧
    (-z.2.1 = 0 ↔ m.2.2 = true) := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [mask]

theorem rank_three {V : Type} [AddCommGroup V] [Module K V]
    (rows : (Fin 4 → K) →ₗ[K] V) (h : Module.finrank K (LinearMap.range rows) = 3)
    (z w : Fin 4 → K) (hz : z 0 = 1) (hw : w 0 = 1)
    (a : rows z = 0) (b : rows w = 0) : z = w := by
  have hdim := rows.finrank_range_add_finrank_ker
  rw [h,Module.finrank_pi] at hdim
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  have eq : K ∙ z = LinearMap.ker rows := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr a)
    · rw [finrank_span_singleton nz]
      simp at hdim; omega
  have mem : w ∈ K ∙ z := eq.symm ▸ (LinearMap.mem_ker.mpr b : w ∈ LinearMap.ker rows)
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp mem
  simp [hz] at hw
  simp [hw]

end Echo
