import NativeShearArithmetic
import NativeShearOther

/-! Compute quadrance and spread with the same generated comparison used for the table. Both signs use the same rectangle comparisons. -/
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
variable {e f g i j k x y z w o a b c r t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ColumnRead (Q : X → X → Prop) (e f : X) (H : X → X → X → Prop) (x y q t : X) :=
  ∃ u v a b g j d c l,
    H x x u ∧ H y y v ∧
    H x y a ∧ H y x b ∧
    Grid Q e f u a g ∧ Grid Q e f b v j ∧
    Rectangle Q e f u v d ∧ ¬ Origin Q d ∧
    Rectangle Q e f a b c ∧ GeneratedPair Q e f g j l ∧
    Rectangle Q e f q d l ∧ Rectangle Q e f t d c


def ColumnQ (Q : X → X → Prop) (e f x y q : X) :=
  ∃ t, ColumnRead Q e f (Follow Q e) x y q t

def ColumnT (Q : X → X → Prop) (e f x y t : X) :=
  ∃ q, ColumnRead Q e f (Follow Q e) x y q t

def OneColumn (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) :=
  Agree A (ColumnQ Q e f) ∨ Agree A (ColumnT Q e f)

variable (s : Start Q e f o)
include s

theorem column_metric {b : Bool} (v : Agree A (Projective.form Q e b)) (x y q t : X) :
    ColumnRead Q e f A x y q t ↔ Projective.metric Q e b x y q t := by
  have p := s.1.spine
  have r := rectangle_iff s
  have w := generated_area p s.2.1
  refine Iff.trans ?_ (direct_gram p s.from_contact b x y q t)
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr (v _ _ _) (and_congr (v _ _ _) (and_congr (v _ _ _) (and_congr (v _ _ _)
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (r _ _ _) (and_congr Iff.rfl
    (and_congr (r _ _ _) (and_congr (w _ _ _) (and_congr (r _ _ _) (r _ _ _)))))))))))

theorem columns_compact (x y q t : X) :
    ColumnRead Q e f (Follow Q e) x y q t ↔ Projective.metric Q e true x y q t :=
  column_metric s (fun _ _ _ => ⟨follow_form s.1.spine,form_follow s.1.spine⟩) x y q t

theorem columns_other (x y q t : X) :
    ColumnRead Q e f (OtherScale Q e) x y q t ↔ Projective.metric Q e false x y q t :=
  column_metric s (fun _ _ _ => other_iff s.1.spine) x y q t

theorem columns_channel : OneColumn Q e f A ↔ Flow.Channel Q e A := by
  have q (x y z : X) : ColumnQ Q e f x y z ↔ quadrance Q e true x y z :=
    exists_congr fun t => columns_compact s x y z t
  have t (x y z : X) : ColumnT Q e f x y z ↔ spread Q e true x y z :=
    exists_congr fun v => columns_compact s x y v z
  exact ⟨fun h => h.imp (fun r x y z => (r x y z).trans (q x y z))
    (fun r x y z => (r x y z).trans (t x y z)),
    fun h => h.imp (fun r x y z => (r x y z).trans (q x y z).symm)
    (fun r x y z => (r x y z).trans (t x y z).symm)⟩

#print axioms ColumnRead
#print axioms ColumnQ
#print axioms ColumnT
#print axioms OneColumn
#print axioms column_metric
#print axioms columns_compact
#print axioms columns_other
#print axioms columns_channel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
