import RHNormalizePath

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A path supplies the same route at its output end. -/
theorem normalize_route (h : ContactPath Q a b x y) (be : Contact.Row Q b e) :
    ContactPath Q e e y y := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  rcases h.2 with ⟨_,z⟩|⟨_,c,⟨_,_,s,_,_,_,bs,cs⟩,_,_,t,_,_,_,ct,yt⟩
  · exact .inl ⟨z,z⟩
  have id (i : X) : Contact.A Q i i := .inl (fun _ => Iff.rfl)
  have es := (be s).mp bs
  exact .inr ⟨c,c,⟨id c,s,s,es,cs,id s,es,cs⟩,id y,t,t,ct,yt,id t,ct,yt⟩

/-- At a self-contact the first normalization exchanges the two
    marks. Its square fixes all rows, giving coverage from e. -/
theorem normalize_cover (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (x : X) : ContactPath Q e e x x := by
  obtain ⟨a,v,ve,h,ea,ae⟩ := normalize_loop sym p loop (.inl (fun _ => Iff.rfl)) loop
  have m := shared_send sym h
  obtain ⟨u,xu⟩ := m.1 x
  obtain ⟨w,uw⟩ := m.1 u
  have xw := inward_fixed sym h.1 (inward_chain m m) ⟨e,ae,ea⟩
    (fun _ => Iff.rfl) (show ∃ i, ContactPath Q a v x i ∧ ContactPath Q a v i w from ⟨u,xu,uw⟩)
  exact normalize_route (inward_name uw (fun t => (xw t).symm)) ve

/-- Re-index a transmitting comparison at any covered point.
    No inverse, solution or global transformation is needed. -/
theorem normalize_rebase (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x)
    (p : KeepsShared Q a v) (ei : ContactPath Q a v e i) :
    ∀ x u, ContactPath Q e i x u ↔ ContactPath Q a v x u := by
  have m := shared_send sym p
  intro x u
  constructor
  · intro path
    obtain ⟨j,xj⟩ := m.1 x
    apply inward_name xj
    rcases path.2 with ⟨zx,zu⟩|⟨z,b,l,r⟩
    · have zj := inward_blank xj zx
      exact fun t => ⟨fun h => (zj t h).elim,fun h => (zu t h).elim⟩
    obtain ⟨c,zc⟩ := m.1 z
    exact normalize_pin sym m zc (normalize_pin sym m ei (fun _ => Iff.rfl) zc l) xj r
  intro xu
  refine ⟨xu.1,?_⟩
  rcases (cover x).2 with ⟨z,_⟩|⟨z,_,⟨_,t,_,et,zt,_⟩,_,s,_,zs,xs,_⟩
  · exact .inl ⟨z,inward_blank xu z⟩
  obtain ⟨b,zb⟩ := m.1 z
  obtain ⟨c,tc⟩ := m.2.1 t
  obtain ⟨d,sd⟩ := m.2.1 s
  have r (j : X) : Contact.A Q j j := .inl (fun _ => Iff.rfl)
  exact .inr ⟨z,b,⟨(zb.1 z).mp (r z),t,c,et,zt,(m.2.2.2.1 tc).1 t (r t),
    m.2.2.2.2 ei tc et,m.2.2.2.2 zb tc zt⟩,(xu.1 x).mp (r x),s,d,zs,xs,
    (m.2.2.2.1 sd).1 s (r s),m.2.2.2.2 zb sd zs,m.2.2.2.2 xu sd xs⟩

#print axioms normalize_route
#print axioms normalize_cover
#print axioms normalize_rebase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
