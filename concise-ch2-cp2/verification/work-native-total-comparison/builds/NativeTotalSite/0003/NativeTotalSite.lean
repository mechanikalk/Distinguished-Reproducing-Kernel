import NativeTotalCompare
import NativeTotalCalibrate

/-! A single saturated reading supplies joint separation, movement on equal rows, activity and the entire unit column of point readings. -/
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

theorem WholeComparison.rows (m : WholeComparison K) : Transport K (SameRow (Links K)) := by
  obtain ⟨e,f,o,p,s⟩ := m.trial
  have j {x y : X} (v : SameRow (Links K) x y) : Variation K e f x y :=
    .inr ⟨fun t _ => v t,fun t _ => v t⟩
  exact ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
    fun a b => (m.motion p s).2.2 (j a) (j b)⟩

theorem WholeComparison.active (m : WholeComparison K) (p : Trial K e f o) :
    ¬ Origin (Links K) e := by
  intro z
  have r : SameRow (Links K) o e := fun t =>
    ⟨fun h => (p.2.1 t h).elim,fun h => (z t h).elim⟩
  have h : ConstantRow K e e := fun x => (m.rows.2.2 r (show SameRow (Links K) x x from
    fun _ => Iff.rfl) e).mp (p.1 x)
  exact p.2.1 e (.inl ⟨e,e,p.1 e,h⟩)

theorem WholeComparison.joint (m : WholeComparison K) (p : Trial K e f o) (s : Transverse K e f)
    (x y : X) (a : Same (Links K) e x y) (b : Same (Links K) f x y) : SameRow (Links K) x y :=
  fun t => (Transport.links (m.motion p s)).edge (.inr ⟨a,b⟩) (variation_self _ _ _ t)

theorem WholeComparison.admits (m : WholeComparison K) : AdmitsRoles (Links K) K := by
  obtain ⟨e,f,o,p,s⟩ := m.trial
  exact ⟨fun _ _ => Or.inl,fun _ _ => links_swap,
    fun r t => (Transport.links (m.motion p s)).edge (.inl r) (variation_self _ _ _ t)⟩

theorem stop_thin (d : Transport K (SameRow (Links K))) (r : JointStop K e f o t) :
    Thin (Links K) := by
  obtain ⟨_,_,_,g,h,_⟩ := r
  have remains := g (fun G _ _ => G (SameRow (Links K))) d
    (fun _ _ _ _ _ i _ _ _ => ⟨i,fun _ _ (k : SameRow (Links K) _ _) z _ => k z⟩)
  intro x y a
  exact (h _ remains x y a).2

theorem WholeComparison.thin (m : WholeComparison K) : Thin (Links K) := by
  obtain ⟨e,f,o,p,s⟩ := m.trial
  obtain ⟨_,_,_,_,_,_,stop,_⟩ := (m.read p s o e e).mp (p.1 e)
  exact stop_thin m.rows stop

theorem Trial.site (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (thin : Thin (Links K)) (joint : ∀ x y, Same (Links K) e x y → Same (Links K) f x y →
      SameRow (Links K) x y) (m : Slide (Links K) f M) (me : M o e)
    (total : ∀ x, Address K e x) : WeakSite (Links K) e f o := by
  have ho := p.2.1
  have g := p.2.2.1
  have c := g.column ne ho
  have zero (x : X) (a : Same (Links K) f o x) (b : Same (Links K) e o x) : x=o :=
    c.anchor ho (joint x o (flip b) (flip a))
  refine ⟨ho,fun _ => links_swap,thin,p.exchange ne (m.along me) joint,fun {_} => zero _,
    c.unit,?_,fun x _ => p.sweep ne m me x⟩
  intro x
  obtain ⟨a,h⟩ := total x
  have r := axis_unit ne ho g h
  refine ⟨a,r,fun rx => c.identify ho (fun _ _ => links_swap) zero m me rx h.1 r,?_⟩
  rcases g.1 a ⟨_,h.1,fun _ => Iff.rfl⟩ with k|⟨_,_,v,t⟩
  · exact .inl k
  have fix := v.fixes ho (fun w => g.pin ne w)
  exact .inr ⟨_,v.parallel,fix,t,fun b u => ((c a h.1).2 b).mp (.inr ⟨_,v.parallel,fix,t,u⟩)⟩

theorem WholeComparison.site (m : WholeComparison K) (p : Trial K e f o) (s : Transverse K e f) :
    WeakSite (Links K) e f o := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,r,me,_⟩,_⟩ := (m.read p s o e e).mp (p.1 e)
  exact p.site (m.active p) m.thin (m.joint p s) r me (m.address p s)

theorem WholeComparison.spine (m : WholeComparison K) (p : Trial K e f o) (s : Transverse K e f) :
    Spine (Links K) e f o := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,r,me,_⟩,_⟩ := (m.read p s o e e).mp (p.1 e)
  exact (m.site p s).spine r me (m.active p)

#print axioms WholeComparison.rows
#print axioms WholeComparison.active
#print axioms WholeComparison.joint
#print axioms WholeComparison.admits
#print axioms stop_thin
#print axioms WholeComparison.thin
#print axioms Trial.site
#print axioms WholeComparison.site
#print axioms WholeComparison.spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
