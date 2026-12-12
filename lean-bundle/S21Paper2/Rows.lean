module
public import S21Paper2.Coverage
@[expose] public section
namespace Echo
open D W
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def reverseStep : D → D
  | A => a | B => b | C => c | a => A | b => B | c => C

theorem inverse_step (k : K) (d : D) (z : Z p) :
    step k (reverseStep d) (step k d z) = z := by
  rcases z with ⟨x,y,u,v⟩
  cases d <;> simp only [reverseStep,step,Prod.mk.injEq] <;> (repeat' constructor) <;> ring

inductive Pair | AB | BC | CA

structure Contact where
  before : List D
  atHit : D
  after : List D
  reported : Mask
  pair : Pair

def gap (d : Pair) (z : Z p) : K :=
  match d with
  | .AB => z.1
  | .BC => z.2.1-z.1
  | .CA => -z.2.1

def selected (d : Pair) (m : Mask) :=
  match d with
  | .AB => m.1
  | .BC => m.2.1
  | .CA => m.2.2

def vector (z : Fin 4 → K) : Z p := (z 0,z 1,z 2,z 3)
def value (k : K) (r : Contact) (z : Fin 4 → K) :=
  gap r.pair (step k r.atHit (advance k (vector z) r.before))

theorem value_affine (k : K) (r : Contact) (x y : Fin 4 → K) (l : K) :
    value k r (x + l • y) = value k r x + l * value k r y := by
  have eq : vector (x + l • y) = affine (vector x) (vector y) l := by
    simp [vector,affine,mul_comm]
  unfold value
  rw [eq,advance_affine,step_affine]
  cases r.pair <;> simp only [gap,affine] <;> ring

def hitRows {ι : Type} (k : K) (r : ι → Contact) : (Fin 4 → K) →ₗ[K] (ι → K) where
  toFun z i := value k (r i) z
  map_add' x y := by
    funext i
    simpa using value_affine k (r i) x y 1
  map_smul' l y := by
    funext i
    have h0 := value_affine k (r i) 0 0 1
    have e : value k (r i) 0 = 0 := by simpa using h0.symm
    simpa [e] using value_affine k (r i) 0 y l

def Matches (k : K) (z : Fin 4 → K) (r : Contact) :=
  r.reported ≠ clear ∧ selected r.pair r.reported = true ∧
  echo k (vector z) (r.before ++ r.atHit :: r.after) = (r.before.length+1,r.reported)

theorem rows_vanish {ι : Type} {k : K} {z : Fin 4 → K} {r : ι → Contact}
    (h : ∀ i, Matches k z (r i)) : hitRows k r z = 0 := by
  funext i
  obtain ⟨hm,hs,hr⟩ := h i
  have m := (exact_fiber _ _ _ _ _ _ hm).mp hr
  have g := (mask_exact _ _).mp m.2
  change value k (r i) z = 0
  unfold value
  cases e : (r i).pair <;> rw [e] at hs
  · exact g.1.mpr hs
  · exact g.2.1.mpr hs
  · exact g.2.2.mpr hs

theorem rank_certificate {ι : Type} (k : K) (r : ι → Contact)
    (rank : Module.finrank K (LinearMap.range (hitRows k r)) = 3)
    {z w : Fin 4 → K} (hz : z 0 = 1) (hw : w 0 = 1)
    (a1 : ∀ i, Matches k z (r i)) (a2 : ∀ i, Matches k w (r i)) : z = w :=
  rank_three _ rank z w hz hw (rows_vanish a1) (rows_vanish a2)

end Echo
