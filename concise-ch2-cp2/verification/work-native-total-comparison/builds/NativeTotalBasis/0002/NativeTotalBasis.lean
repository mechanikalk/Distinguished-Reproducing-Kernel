import NativeTotalAction

/-! Trials use two sorts of label symmetry. A simultaneous motion turns the table, and paired changes of the two positions act along lines. -/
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

def Partner (K : X → X → X → Prop) (x y : X) := ∃ M N, LinkedPair K M N ∧ M x y

def AxisOrbit (K : X → X → X → Prop) (e o : X) :=
  (∀ a, Aligned (Links K) e a → a=o ∨ Partner K e a) ∧
  ∀ a b, Partner K e a → Partner K e b → Radial (Links K) a b

def Orient (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ y, LabelOrbit K x y ∧ Aligned (Links K) e y

def StableSwap (K : X → X → X → Prop) (e f : X) :=
  ∃ D, Transport K D ∧ D e f ∧ D f e ∧
    ∀ k j x y, ¬ Origin (Links K) k → D k j → SameRow (Links K) k j →
      Partner K k x → D x y → SameRow (Links K) x y

def Trial (K : X → X → X → Prop) (e f o : X) :=
  ConstantRow K o e ∧ Origin (Links K) o ∧ AxisOrbit K e o ∧ Orient K e ∧ StableSwap K e f

theorem Partner.aligned (m : Partner K x y) : Aligned (Links K) x y := by
  obtain ⟨_,_,p,h⟩ := m
  exact p.1.aligned h

theorem Partner.live (m : Partner K x y) (nx : ¬ Origin (Links K) x) : ¬ Origin (Links K) y := by
  obtain ⟨_,_,p,h⟩ := m
  exact fun z => nx ((p.zero h).mpr z)

theorem AxisOrbit.pin (a : AxisOrbit K e o) (ne : ¬ Origin (Links K) e)
    (hx : Origin (Links K) x) : x=o :=
  (a.1 x ⟨_,zero_axis hx,fun _ => Iff.rfl⟩).elim id (fun m => (m.live ne hx).elim)

theorem AxisOrbit.regular (a : AxisOrbit K e o) (ne : ¬ Origin (Links K) e)
    (z : Origin (Links K) o) (b : Aligned (Links K) e x)
    (r : SameRow (Links K) x y) : y=x := by
  have by' : Aligned (Links K) e y := by
    obtain ⟨_,g,s⟩ := b
    exact ⟨_,g,fun t => (s t).trans (r t)⟩
  rcases a.1 x b with eq|l
  · subst x
    exact a.pin ne (fun t h => z t ((r t).mpr h))
  rcases a.1 y by' with eq|m
  · subst y
    exact (l.live ne (fun t h => z t ((r t).mp h))).elim
  exact (a.2 y x m l).elim id fun no => (l.live ne fun t h => no ⟨t,(r t).mp h,h⟩).elim

theorem total_constant_dilation (z : Origin Q o) : Dilation Q (fun _ y => y=o) := by
  refine ⟨fun _ => ⟨_,rfl⟩,?_,?_⟩
  · rintro _ _ rfl
    exact zero_axis z
  rintro _ _ _ _ _ _ _ rfl rfl
  exact ident

theorem AxisOrbit.column (a : AxisOrbit K e o) (ne : ¬ Origin (Links K) e)
    (z : Origin (Links K) o) : ColumnAccess (Links K) e o := by
  intro x r
  have b : Aligned (Links K) e x := ⟨_,r,fun _ => Iff.rfl⟩
  have cover := a.1 x b
  constructor
  · rcases cover with h|⟨_,_,p,s⟩
    · exact ⟨_,total_constant_dilation z,h⟩
    exact ⟨_,p.dilate,r,_,s,fun _ => Iff.rfl⟩
  intro y
  constructor
  · rintro (⟨u,v⟩|⟨_,p,_,q,t⟩)
    · exact v.trans u.symm
    apply a.regular ne z b
    intro j
    have eq (nj : ¬ Origin (Links K) j) := (p.compare nj q t).mp ident j (.inl rfl)
    exact ⟨fun h => (eq fun k => k x (links_swap h)).mp h,fun h => (eq fun k => k y (links_swap h)).mpr h⟩
  rintro rfl
  rcases cover with h|⟨_,_,p,s⟩
  · exact .inl ⟨h,h⟩
  exact .inr ⟨_,p.parallel,p.fixes z (fun h => a.pin ne h),s,s⟩

#print axioms Partner
#print axioms AxisOrbit
#print axioms Orient
#print axioms StableSwap
#print axioms Trial
#print axioms Partner.aligned
#print axioms Partner.live
#print axioms AxisOrbit.pin
#print axioms AxisOrbit.regular
#print axioms total_constant_dilation
#print axioms AxisOrbit.column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
