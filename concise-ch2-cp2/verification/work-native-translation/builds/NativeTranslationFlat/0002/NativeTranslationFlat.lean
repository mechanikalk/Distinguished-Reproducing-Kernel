import NativeTranslationSection

/-! A uniform incidence row has to be empty. Otherwise the point common to all rows collapses every radial probe, contradicting the recorded column. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def UniformRow (Q : X → X → Prop) (o : X) := ∀ x y, Q o x → Q o y

def FlatValues (K : X → X → X → Prop) (o : X) := ∀ x y z, K o x z ↔ K o y z

structure PivotSection (Q : X → X → Prop) (e f o : X) : Prop where
  reverse : ∀ {a x}, ImagePoint Q e o a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Rotation Q e o
  column : UnitColumn Q e f
  labels : ChecksLabels Q e f o

theorem flat_uniform (h : FlatValues K o) : UniformRow (KernelEdges K) o :=
  fun x y ⟨z,w,r,v⟩ => ⟨z,w,(h x y z).mp r,v⟩

theorem probe_at_identity (h : SameProbes Q x e y e) : Q x e ↔ Q y e := by
  have m : Dilation Q Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun t => .inl t,by rintro _ _ _ _ _ _ u rfl rfl; exact u⟩
  constructor
  · intro t
    obtain ⟨_,rfl,v⟩ := (h _ m).mp ⟨_,rfl,t⟩
    exact v
  intro t
  obtain ⟨_,rfl,v⟩ := (h _ m).mpr ⟨_,rfl,t⟩
  exact v

theorem PivotSection.origin (h : PivotSection Q e f o) (r : UniformRow Q o) : Origin Q o := by
  intro u q
  have all (x : X) := r u x q
  have common (x : X) := h.reverse (.inl rfl) (all x)
  have agree (x : X) : Q x e ↔ Q e e := by
    obtain ⟨a,ra,v,_⟩ := section_probe h.column x
    have eq := ra.resolve_right (fun miss => miss ⟨o,common e,common a⟩)
    subst a
    exact probe_at_identity v
  have fe := (agree f).mpr ((agree o).mp (all e))
  obtain ⟨_,_,m,mf,t,_⟩ := h.orbits f
  obtain ⟨_,me⟩ := m.left e
  exact (h.labels _ _ (label_refl Q e)).2.1 f (.inl rfl) (image_self Q f o)
    ((m.edge me mf).mpr (h.reverse t ((m.edge mf me).mp fe)))

theorem pivot_section : PivotSection Q e f o ∧ UniformRow Q o ↔ SectionTest Q e f o :=
  ⟨fun ⟨h,r⟩ => ⟨h.origin r,h.reverse,h.exchange,h.orbits,h.column,h.labels⟩,
    fun h => ⟨⟨h.reverse,h.exchange,h.orbits,h.column,h.labels⟩,fun _ _ v => (h.origin _ v).elim⟩⟩

#print axioms UniformRow
#print axioms FlatValues
#print axioms PivotSection
#print axioms flat_uniform
#print axioms probe_at_identity
#print axioms PivotSection.origin
#print axioms pivot_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
