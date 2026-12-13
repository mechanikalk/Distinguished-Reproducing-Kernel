import Domain
import DomainWeights
import BooleanDomain

/-!
Every argument of the internal event has a proof of membership. Neither
the equality table nor an arbitrary matrix is used to rebuild the output.
A mass is represented by a table having that same profile in every row.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
namespace Joint
variable {X : Type} {H : Kernel X} {C : Rule X} {w : Mass X}

def profile (w : Mass X) : Kernel X := fun _ y => w y
abbrev Entry (H : Kernel X) := {A : Kernel X // Generated H A}

structure Internal (H : Kernel X) where
  k : Entry H
  mass : Entry H
  rule : Entry H → Entry H → Entry H

def restrict (d : DomainReturn C H (Generated H)) (m : Generated H (profile w)) :
    Internal H where
  k := ⟨H,d.includes⟩
  mass := ⟨profile w,m⟩
  rule A B := ⟨C A.val B.val,d.closed _ _ A.property B.property⟩

/-- This computation has access only to admitted entries and their rule. -/
def internalStep (p : Internal H) : Internal H :=
  ⟨p.rule p.k p.k,p.rule p.mass p.k,fun A B => p.rule (p.rule A p.k) B⟩

/-- Compute the new domain from the returned kernel. The argument H in
the type alone does not supply equality of the two generated domains. -/
def newDomain (p : Internal H) : Domain X := Generated (internalStep p).k.val

theorem exact_internal (d : DomainReturn C H (Generated H))
    (m : Generated H (profile w)) :
    internalStep (restrict d m) = restrict d m := by
  let p := restrict d m
  have right (A : Entry H) : p.rule A p.k = A :=
    Subtype.ext ((d.maximal _).mp A.property).2
  change Internal.mk (p.rule p.k p.k) (p.rule p.mass p.k)
    (fun A B => p.rule (p.rule A p.k) B) = p
  simp only [right]

theorem domain_returned (d : DomainReturn C H (Generated H))
    (m : Generated H (profile w)) :
    newDomain (restrict d m) = Generated H := by
  unfold newDomain
  rw [exact_internal d m]
  rfl

/-- All generated entries occur as outputs. A prescribed A can be made
by using K on its left, entirely inside the domain. -/
theorem internal_onto (d : DomainReturn C H (Generated H))
    (m : Generated H (profile w)) (A : Entry H) :
    ∃ B E, (internalStep (restrict d m)).rule B E = A := by
  rw [exact_internal d m]
  exact ⟨(restrict d m).k,A,Subtype.ext ((d.maximal _).mp A.property).1⟩

/-- It suffices to check unit row sums when H is symmetric and the
measure is counting measure. -/
theorem unit_profile {xs : List X} (fix : square xs H = H)
    (sym : ∀ x y, H x y = H y x)
    (rows : ∀ x, (xs.map (H x)).sum = 1) :
    Generated H (profile (fun _ => 1)) := by
  have ret : product xs (fun _ => 1) H H = H := by
    have eq : product xs (fun _ => 1) H H = square xs H := by
      funext x y
      simp [product,square]
    exact eq.trans fix
  apply (generated_iff_supported ret).mpr
  constructor
  · funext x y
    simp only [product,profile,Rat.mul_one]
    exact rows x
  · funext x y
    have eq : (fun z => H z y) = H y := funext fun z => sym z y
    simp only [product,profile,Rat.one_mul,eq]
    exact rows y

/-- The intrinsic domain cannot silently contain the equality probe
from the earlier whole-table test when a negative entry is present. -/
theorem equality_outside {xs : List X} {L : Law X} {Q : X → X → Prop}
    {j : X → X} {D : Data X}
    (t : JointTest L Q j xs D) (x : X) : ¬ Generated D.k (tag D.k) := by
  intro gen
  have supp := ((extends_joint t).maximal _).mp gen
  rw [t.uses] at supp
  have eq := BoolTest.equality_diagonal t.sites t.identifies supp x (j x)
  have neg := (t.selects x (j x)).mpr rfl
  have pos := t.positive (j x)
  have bad := (Rat.mul_neg_iff_of_pos_right pos).mpr neg
  rw [eq] at bad
  unfold tag at bad
  split at bad <;> grind only

#print axioms exact_internal
#print axioms domain_returned
#print axioms internal_onto
#print axioms unit_profile
#print axioms equality_outside
end Joint

open Joint
namespace Six

theorem six_test : JointTest law Q turn sites (canonical K) :=
  jointTest_of_square datum complete_tuples (recognizes_of_pairs pair_complete)
    generated symmetric unweighted (associative _)

theorem mass_inside : Generated K (profile (fun _ => 1)) := by
  apply unit_profile reproduce symmetric
  rintro ⟨s,i⟩
  cases s <;> cases i <;> decide +kernel

/-- Even without the ambient equality test, asking the mass profile
itself to be generated eliminates the uneven weights for this fixed K. -/
theorem intrinsic_weights (w : Mass Pt) :
    compose w K K = K ∧ Generated K (profile w) ↔ w = fun _ => 1 := by
  constructor
  · rintro ⟨fix,g⟩
    obtain ⟨u,v,sum,columns⟩ := (weight_family w).mp fix
    have right := (g.supported_by ((compose_one K).trans reproduce)).2
    have test := congrFun (congrFun right (false,Col.a)) (false,Col.a)
    simp [product,profile,sites,List.sum_cons,K,code,side,column,
      (columns _).1,(columns _).2] at test
    funext x
    rcases x with ⟨s,i⟩
    obtain ⟨l,r⟩ := columns i
    cases s <;> grind only
  · rintro rfl
    exact ⟨(compose_one K).trans reproduce,mass_inside⟩

def inside : Internal K := restrict (extends_joint six_test) mass_inside

theorem all_internal :
    internalStep inside = inside ∧ newDomain inside = Generated K ∧
    (∀ A : Entry K, ∃ B E, (internalStep inside).rule B E = A) ∧
    ¬ Generated K (tag K) ∧ ¬ Generated K (BoolTest.indicator K) ∧
    (∀ e f, ¬ First Q e f) ∧ (∀ e f i, ¬ Third Q e f i) :=
  ⟨exact_internal (extends_joint six_test) mass_inside,
   domain_returned (extends_joint six_test) mass_inside,
   internal_onto (extends_joint six_test) mass_inside,
   equality_outside six_test (false,Col.a),
   fun g => BoolTest.six_rejected (((extends_joint six_test).maximal _).mp g),
   fails_first,fails_third⟩

#print axioms six_test
#print axioms mass_inside
#print axioms intrinsic_weights
#print axioms all_internal
end Six

namespace BoolTest.Eight

theorem mass_inside : Generated K (profile (fun _ => 1)) :=
  unit_profile reproduce.2.2 symmetric row_sum

def inside : Internal K := restrict (extends_joint passes) mass_inside

theorem indicator_inside : Generated K Z := ((extends_joint passes).maximal _).mpr indicator_supported

/-- The numerical kernel, the actual incidence table and the mass all
lie in the domain. A rectangle still survives the formal grid tests. -/
theorem internal_obstruction :
    JointTest law Q turn sites D ∧ DomainReturn D.rule K (Generated K) ∧
    Generated K Z ∧ (∀ x y, Z x y = 1 ↔ Q x y) ∧
    ¬ Generated K (tag K) ∧ internalStep inside = inside ∧
    newDomain inside = Generated K ∧
    (∀ A : Entry K, ∃ B E, (internalStep inside).rule B E = A) ∧
    LeanPencils Q e f ∧ Box Q ∧ ¬ Second Q e f i ∧
    ∀ x y z, ¬ LocalBook.Pressure Q x y z :=
  ⟨passes,extends_joint passes,indicator_inside,indicator_reads,equality_outside passes e,
    exact_internal (extends_joint passes) mass_inside,
    domain_returned (extends_joint passes) mass_inside,
    internal_onto (extends_joint passes) mass_inside,
    grid,box,fails_second,no_pressure⟩

#print axioms mass_inside
#print axioms indicator_inside
#print axioms internal_obstruction
end BoolTest.Eight
end Concise.NativeIncidenceDiagram.SymmetryTest
