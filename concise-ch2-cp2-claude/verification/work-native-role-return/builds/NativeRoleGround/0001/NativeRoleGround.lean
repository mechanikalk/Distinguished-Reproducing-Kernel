import NativeRoleInference

/-! A truncation theorem for the simultaneous closure. A derived scalar return is always an actual scan return once the geometry is recovered. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem scan_diagonal (p : Spine Q e f o) (c : Abelian Q e f)
    (s : Observe Q K e f o e e t) : TableReturnTo Q K e f o t := by
  obtain ⟨_,_,_,tick,r,cell,path⟩ := s
  obtain rfl := entry_unique p tick cell
  exact (path.same_factors p c).symm ▸ r

theorem scan_closed (p : Spine Q e f o) (c : Abelian Q e f) (K : X → X → X → Prop) :
    Subtable (StepTable Q K e f o (Observe Q K e f o)) (Observe Q K e f o) := by
  rintro x y z ⟨h,t,b,tick,r,cell,path⟩
  exact ⟨h,t,b,tick,r.elim id (scan_diagonal p c),cell,path⟩

theorem derivation_scan (p : Spine Q e f o) (c : Abelian Q e f) (K : X → X → X → Prop) :
    Agree (Derives Q K e f o) (Observe Q K e f o) :=
  fun x y z => ⟨fun g => g _ (scan_closed p c K),derives_scan Q K e f o x y z⟩

theorem Founded.order (g : Founded K e f o) : Abelian (Participation K) e f :=
  g.expansion.recognized_iff.mp (g.expansion.recognizes (admits_participation K).2.2)

theorem Founded.fixed (g : Founded K e f o) : RoleFixed K e f o :=
  ⟨g.1,g.2.1,fun x y z => (g.2.2 x y z).trans (derivation_scan g.expansion.spine g.order K x y z)⟩

theorem founded_role_iff : Founded K e f o ↔ RoleFixed K e f o := by
  refine ⟨Founded.fixed,fun g => ⟨g.1,g.2.1,?_⟩⟩
  have c : Abelian (Participation K) e f := g.observed.recognized_iff.mp g.recognized
  exact fun x y z => (g.2.2 x y z).trans (derivation_scan g.observed.spine c K x y z).symm

theorem founded_iff : Founded K e f o ↔ Datum K e f o :=
  founded_role_iff.trans role_fixed_iff

theorem founded_irredundant :
    Founded K e f o ↔ Irredundant (Participation K) K e f o := by
  refine Iff.trans founded_role_iff ?_
  refine Iff.trans ?_ (irredundant_iff.trans minimal_role_iff).symm
  exact ⟨fun g => ⟨g,g.edges⟩,And.left⟩

theorem Founded.all_rules (g : Founded K e f o) (x y z : X) :
    K x y z ↔ ∀ L, Subtable (StepTable (Participation K) K e f o L) L → L x y z :=
  g.2.2 x y z

theorem Founded.all_alternatives (g : Founded K e f o) (x y z : X) :
    K x y z ↔ ∀ L, Alternative (Participation K) L e f o → L x y z :=
  (minimal_is_least (irredundant_iff.mp (founded_irredundant.mp g)) x y z).trans
    (necessary_alternatives g.fixed.tests x y z)

#print axioms scan_diagonal
#print axioms scan_closed
#print axioms derivation_scan
#print axioms Founded.order
#print axioms Founded.fixed
#print axioms founded_role_iff
#print axioms founded_iff
#print axioms founded_irredundant
#print axioms Founded.all_rules
#print axioms Founded.all_alternatives
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
