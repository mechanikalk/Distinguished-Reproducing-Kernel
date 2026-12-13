import NativeIntrinsicTestMotion

/-! Recover the complete factor strip from the marked incidence geometry and its anchor, with both scalar factors kept in order. -/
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

theorem form_contact_equiv (p : Spine Q e f o) (anc : Anchor Q e)
    (v : Agree K (Projective.form Q e true)) : Equivalent Q (Touches K o) := by
  have edge {x y : X} : Q x y ↔ K x y o := by
    obtain ⟨_,_,h,_⟩ := form_value p true x y
    exact ⟨fun k => (v _ _ _).mpr ((contact_level p anc h).mp k ▸ h),
      fun k => (contact_level p anc ((v _ _ _).mp k)).mpr rfl⟩
  exact fun _ _ => ⟨fun k => .inl (edge.mp k),
    fun h => h.elim edge.mpr (fun k => p.symmetric (edge.mpr k))⟩

theorem form_fixed (p : Spine (Touches K o) e f o) (anc : Anchor (Touches K o) e)
    (v : Agree K (Projective.form (Touches K o) e true)) : FactorFixed K e f o := by
  have t := form_along p anc v
  have all (S) (m : Transport K S) := Transport.touches m o
  have eq : Agree K (DrawFactor (Touches K o) e f o) :=
    fun x y z => (v _ _ _).trans (drawn_form p x y z).symm
  have c := column_test p anc
  refine ⟨⟨fun _ _ k => (p.origin _ k).elim,trades_of_swap all t.1,avoid_along p t all,
    ?_,?_,?_,fun _ _ => eq _ _ _⟩,eq⟩
  · intro x y z l r k
    have g := (eq _ _ _).mp l
    have j := (eq _ _ _).mp r
    have row := locate_column p g j k
    exact ⟨row,p.thin row,fun a => c.2.2.1 x y z a (link a k) g j⟩
  · exact fun x => (exists_congr fun z => eq x e z).mpr (c.1 x)
  exact fun z rz => (exists_congr fun x => eq x e z).mpr (c.2.1 z rz)

theorem spine_geometry (p : Spine Q e f o) (anc : Anchor Q e) : FactorGeometry Q e f o := by
  have v := drawn_form p
  have b := form_contact_equiv p anc v
  exact ⟨fun _ _ => (b _ _).symm,
    (form_fixed (spine_under b p) (anchor_under b anc)
      (fun x y z => (v _ _ _).trans (b.form e true x y z))).1⟩

theorem spine_geometry_iff : FactorGeometry Q e f o ↔ Spine Q e f o ∧ Anchor Q e :=
  ⟨fun h => ⟨h.spine,h.anchor⟩,fun ⟨p,a⟩ => spine_geometry p a⟩

#print axioms form_contact_equiv
#print axioms form_fixed
#print axioms spine_geometry
#print axioms spine_geometry_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
