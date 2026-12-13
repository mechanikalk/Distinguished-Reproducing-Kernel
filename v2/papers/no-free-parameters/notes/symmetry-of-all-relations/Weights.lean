import PairOrbits

/-!
Recovery of the weights for the six sites. Exact return of K alone leaves
one parameter. Transport of the mass at a single exchanged pair fixes it.
-/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six
open Col

def compose (w : Pt → Rat) (A B : Kernel Pt) : Kernel Pt :=
  fun x y => (sites.map (fun z => A x z * w z * B z y)).sum

theorem compose_one (A : Kernel Pt) : compose (fun _ => 1) A A = square sites A := by
  funext x y
  simp [compose,square]

theorem associative (w : Pt → Rat) (A B C : Kernel Pt) :
    compose w (compose w A B) C = compose w A (compose w B C) := by
  funext x y
  simp [compose,sites,List.sum_cons]
  grind only

/-- One mass for each side is necessary and sufficient. Their sum is forced. -/
theorem weight_family (w : Pt → Rat) :
    compose w K K = K ↔ ∃ u v : Rat, u + v = 2 ∧
      ∀ j, w (false,j) = u ∧ w (true,j) = v := by
  constructor
  · intro h
    have haa := congrFun (congrFun h (false,a)) (false,a)
    have hbb := congrFun (congrFun h (false,b)) (false,b)
    have hcc := congrFun (congrFun h (false,c)) (false,c)
    have hab := congrFun (congrFun h (false,a)) (false,b)
    have hac := congrFun (congrFun h (false,a)) (false,c)
    simp [compose,sites,List.sum_cons,K,code,side,column] at haa hbb hcc hab hac
    refine ⟨w (false,a),w (true,a),?_,?_⟩
    · grind only
    · intro j
      cases j <;> grind only
  · rintro ⟨u,v,add,eq⟩
    funext x y
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    cases s <;> cases t <;> cases i <;> cases j <;>
      simp [compose,sites,List.sum_cons,K,code,side,column,(eq _).1,(eq _).2] <;>
      grind only

theorem weights_iff (w : Pt → Rat) (transport : ∀ x, w (turn x) = w x) :
    compose w K K = K ↔ w = fun _ => 1 := by
  constructor
  · intro h
    obtain ⟨u,v,add,eq⟩ := (weight_family w).mp h
    have same : v = u := (eq a).2.symm.trans ((transport (false,a)).trans (eq a).1)
    funext x
    rcases x with ⟨s,j⟩
    obtain ⟨left,right⟩ := eq j
    cases s <;> grind only
  · rintro rfl
    rw [compose_one,reproduce]

/-- Pull both arguments along the intrinsic exchange of the two sides. -/
def turnTable (A : Kernel Pt) : Kernel Pt := fun x y => A (turn x) (turn y)

/-- Applying the whole rule to singleton tests reads off every mass. -/
theorem compose_injective {w v : Pt → Rat} (h : compose w = compose v) : w = v := by
  funext x
  have eq := congrFun (congrFun (congrFun (congrFun h
    (fun _ z => if z=x then 1 else 0)) (fun _ _ => 1)) x) x
  rcases x with ⟨s,i⟩
  cases s <;> cases i <;> simp [compose,sites,List.sum_cons] at eq <;> grind only

theorem compose_transport (w : Pt → Rat) (A B : Kernel Pt) :
    turnTable (compose w A B) =
      compose (fun x => w (turn x)) (turnTable A) (turnTable B) := by
  funext x y
  simp [turnTable,compose,sites,List.sum_cons,turn]
  grind only

theorem compose_transport_iff (w : Pt → Rat) :
    (∀ A B, (fun x y => compose w A B (turn x) (turn y)) =
      compose w (fun x y => A (turn x) (turn y)) (fun x y => B (turn x) (turn y))) ↔
      ∀ x, w (turn x) = w x := by
  change (∀ A B, turnTable (compose w A B) = compose w (turnTable A) (turnTable B)) ↔ _
  constructor
  · intro h
    have inv (A : Kernel Pt) : turnTable (turnTable A) = A := by
      funext x y
      simp [turnTable,turn_twice]
    suffices h' : (fun x => w (turn x)) = w from fun x => congrFun h' x
    apply compose_injective
    funext A B
    have eq := h (turnTable A) (turnTable B)
    rw [compose_transport,inv,inv] at eq
    exact eq
  · intro h A B
    rw [compose_transport,show (fun x => w (turn x)) = w from funext h]

#print axioms compose_injective
#print axioms compose_transport
#print axioms compose_transport_iff
#print axioms compose_one
#print axioms associative
#print axioms weight_family
#print axioms weights_iff
end Concise.NativeIncidenceDiagram.SymmetryTest.Six
