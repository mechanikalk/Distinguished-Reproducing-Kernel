import InternalIncidence

set_option autoImplicit false
set_option genInjectivity false

-- RHInwardFix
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

/-- One shared comparison propagates a fixed row. Only the forward
    implication for contacts is used, first at the shared test and
    then at the new point. -/
theorem inward_across (sym : ∀ x y, Q x y → Q y x) (p : Transmits Q H G)
    (ea : H e a) (same : Contact.Row Q e a) (xu : H x u)
    (et' : Q e t) (xt : Q x t) : Contact.Row Q x u := by
  obtain ⟨_,right,keep,other,edge⟩ := p
  obtain ⟨v,tv⟩ := right t
  have av := edge ea tv et'
  have sv := ge_touch (frame_direction.mp ((other tv).1 t
    (.inl (fun _ => Iff.rfl)))) (sym _ _ et') (sym _ _ ((same v).mpr av))
  exact ge_touch (frame_direction.mp ((keep xu).1 x (.inl (fun _ => Iff.rfl))))
    xt (sym _ _ ((sv u).mpr (sym _ _ (edge xu tv xt))))


/-- Two shared tests reach every live point. Any forward comparison
    fixing the reference row fixes every row in its first slot. -/
theorem inward_fixed (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ u, ContactPath Q e b x u)
    (p : Transmits Q H G) (ea : H e a) (same : Contact.Row Q e a)
    (xu : H x u) : Contact.Row Q x u := by
  obtain ⟨_,_,h⟩ := cover x
  rcases h with ⟨zx,_⟩|⟨z,_,⟨_,t,_,et',zt,_⟩,_,s,_,zs,xs,_⟩
  · have zu := (p.2.2.1 xu).2 zx
    exact fun i => ⟨fun h => (zx i h).elim,fun h => (zu i h).elim⟩
  obtain ⟨i,zi⟩ := p.1 z
  have eq := inward_across sym p ea same zi et' zt
  exact inward_across sym p zi eq xu zs xs


/-- Fixing the first mark forces both slots to fix all rows. -/
theorem inward_both (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (cover : ∀ x, ∃ u, ContactPath Q e b x u)
    (p : Transmits Q H G) (ee : H e e) :
    (∀ {x u}, H x u → Contact.Row Q x u) ∧ (∀ {x u}, G x u → Contact.Row Q x u) := by
  refine ⟨fun h => inward_fixed sym cover p ee (fun _ => Iff.rfl) h,?_⟩
  obtain ⟨left,right,keep,other,edge⟩ := p
  obtain ⟨a,ea⟩ := right e
  have same := ge_touch (frame_direction.mp ((other ea).1 e
    (.inl (fun _ => Iff.rfl)))) loop (sym _ _ (edge ee ea loop))
  have q : Transmits Q G H :=
    ⟨right,left,other,keep,fun h k r => sym _ _ (edge k h (sym _ _ r))⟩
  intro x u xu
  exact inward_fixed sym cover q ea same xu

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHInwardInverse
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

/-- To reverse a candidate comparison at every point, it suffices
    to reach the unit from a single image of the unit. The candidate
    already carries one point to the unit. -/
theorem inward_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (p : SendsContacts Q e a b) (q : SendsContacts Q e c d)
    (ue : ContactPath Q e a u e) (ei : ContactPath Q e a e i)
    (ij : ContactPath Q e c i j) (je : ContactPath Q e c j e) :
    PathReturn Q e a b := by
  let H := ContactPath Q e a
  let G := ContactPath Q e b
  let P := ContactPath Q e c
  let R := ContactPath Q e d
  let A (x z : X) := ∃ y, P x y ∧ P y z
  let B (x z : X) := ∃ y, R x y ∧ R y z
  have m : Transmits Q H G := inward_send p
  have n : Transmits Q A B := inward_chain (inward_send q) (inward_send q)
  have back := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  obtain ⟨v,r,er,rv⟩ := n.1 e
  have uv := back.1 ⟨e,ue,r,er,rv⟩
  have eu : A e u := ⟨r,er,inward_name rv (fun t => (uv t).symm)⟩
  have forth := inward_both sym loop (b:=a) m.1 (inward_chain n m) ⟨u,eu,ue⟩
  refine ⟨p.1,?_,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,xs⟩ := n.2.1 x
    obtain ⟨i,ri⟩ := m.1 r
    obtain ⟨j,sj⟩ := m.2.1 s
    exact ⟨r,s,inward_name ri (fun t => (forth.1 ⟨r,xr,ri⟩ t).symm),
      inward_name sj (fun t => (forth.2 ⟨s,xs,sj⟩ t).symm)⟩
  intro x y r s xr ys
  refine ⟨p.2 _ _ _ _ xr ys,?_⟩
  intro rs
  obtain ⟨i,ri⟩ := n.1 r
  obtain ⟨j,sj⟩ := n.2.1 s
  have xj := (back.1 ⟨r,xr,ri⟩ j).mpr (n.2.2.2.2 ri sj rs)
  exact sym _ _ ((back.2 ⟨s,ys,sj⟩ x).mpr (sym _ _ xj))


/-- Every candidate actually used by the inward rule is onto in
    both slots and reflects every contact. -/
theorem inward_return (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → ReachesUnit Q e x)
    (p : SendsContacts Q e a b) (ue : ContactPath Q e a u e) :
    PathReturn Q e a b := by
  obtain ⟨i,v,ei,ev⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨_,_,_,q,ij,je⟩
  · exact (z v (p.2 _ _ _ _ ei ev loop)).elim
  exact inward_inverse sym loop p q ue ei ij je

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHInwardEvery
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

/-- No initial return of the particular comparison is needed.
    Use inward reachability at its image i of the reference.
    The return used there is already reversible by inward_return. -/
theorem inward_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → ReachesUnit Q e x) :
    SendsContacts Q e a b ↔ PathReturn Q e a b := by
  refine ⟨?_,fun r => ⟨r.1,fun x y u v h k => (r.2.2 x y u v h k).mp⟩⟩
  intro p
  obtain ⟨i,v,ei,ev⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨c,d,j,q,ij,je⟩
  · exact (z v (p.2 _ _ _ _ ei ev loop)).elim
  have m := inward_send p
  have n := inward_chain (inward_send q) (inward_send q)
  have fixed := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  have r := repeat_paired.mp (incidence_return.mp (inward_return sym loop axis q je))
  have rev := rb_shift_back (sc_join r r)
  obtain ⟨u,eu⟩ := n.1 e
  obtain ⟨x,ux⟩ := m.1 u
  obtain ⟨y,xy⟩ := n.1 x
  have xe := rw_pair_congr rev xy eu (am_rev (fixed.1 ⟨x,ux,xy⟩))
  exact inward_return sym loop axis p (inward_name ux xe)


/-- Turn two applications around. The direction test is not
    needed once the forward comparison has been made reversible. -/
theorem inward_reverse (sym : ∀ x y, Q x y → Q y x)
    (r : PathReturn Q e a b) (xu : ContactPath Q e a x u)
    (uy : ContactPath Q e a u y) :
    ∃ c d, PathReturn Q e c d ∧ ContactPath Q e c y u ∧ ContactPath Q e c u x := by
  have p := repeat_paired.mpr (rb_shift_back (repeat_paired.mp (incidence_return.mp r)))
  obtain ⟨c,ec⟩ := p.1.1 e
  obtain ⟨d,ed⟩ := p.2.1.1 e
  have routes (t : X) : ContactPath Q e e t t := by
    obtain ⟨_,_,h,_⟩ := r.1 t
    exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h
  exact ⟨c,d,incidence_return.mpr (incidence_pair sym routes p ec ed),
    incidence_lift p ec uy (routes y),incidence_lift p ec xu (routes u)⟩


/-- An entire direction can be checked by asking for a return
    to one point, with only forward preservation of contacts. -/
theorem inward_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ↔
    (∀ x, Contact.A Q e x → PathAxis Q e x) := by
  constructor
  · intro axis x ex
    rcases axis x ex with z|⟨a,b,u,p,xu,ue⟩
    · exact .inl z
    have r := (inward_every sym loop axis).mp p
    have h := repeat_paired.mpr (rb_shift_back (repeat_paired.mp (incidence_return.mp r)))
    obtain ⟨v,ev⟩ := h.2.1.1 e
    have routes (t : X) : ContactPath Q e e t t := by
      obtain ⟨_,_,g,_⟩ := r.1 t
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl g
    exact .inr ⟨u,v,incidence_return.mpr (incidence_pair sym routes h ue ev),
      incidence_lift h ue ue (routes e),incidence_lift h ue xu (routes u)⟩
  intro axis x ex
  rcases axis x ex with z|⟨a,b,p,eu,ux⟩
  · exact .inl z
  obtain ⟨_,_,r,xu,ue⟩ := inward_reverse sym p eu ux
  exact .inr ⟨_,_,a,⟨r.1,fun i j k l h t => (r.2.2 i j k l h t).mp⟩,xu,ue⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSharedPartner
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

/-- This is the candidate second slot, defined by the entire column.
    All names of a matching row are allowed. -/
def SharedColumn (Q : X → X → Prop) (e a t s : X) :=
  (∀ k, Contact.A Q k t → Contact.A Q k s) ∧
  (Origin Q t → Origin Q s) ∧
  ∀ x u, ContactPath Q e a x u → Q x t → Q u s


/-- Two replacements for a test that make even one common hit
    are the same row. Only (4) and symmetry enter this step. -/
theorem shared_pin (sym : ∀ x y, Q x y → Q y x)
    (hs : ∀ k, Contact.A Q k t → Contact.A Q k s)
    (hr : ∀ k, Contact.A Q k t → Contact.A Q k r)
    (us : Q u s) (ur : Q u r) : Contact.Row Q s r :=
  ge_touch (frame_direction.mp (hr s (local_incidence (hs t (.inl (fun _ => Iff.rfl))))))
    (sym _ _ us) (sym _ _ ur)


/-- Use a single incident row twice. Pair it in turn with each
    incident row. The first hit pins every resulting test to the
    same row. For a blank the original name itself suffices. -/
theorem shared_column (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q e a) (t : X) :
    ∃ s, SharedColumn Q e a t s := by
  obtain ⟨_,_,p⟩ := h.1 t
  rcases p with ⟨zero,_⟩|⟨_,_,_,_,i,_,_,ti,_⟩
  · exact ⟨t,fun _ l => l,fun l => l,fun x _ _ xt => (zero x (sym _ _ xt)).elim⟩
  obtain ⟨u,iu⟩ := h.1 i
  have it := sym _ _ ti
  obtain ⟨s,hs,us,_⟩ := h.2 i i t u u it it iu iu
  refine ⟨s,hs,fun z => (z i ti).elim,?_⟩
  intro y v yv yt
  obtain ⟨r,hr,ur,vr⟩ := h.2 i y t u v it yt iu yv
  exact (rw_column sym (shared_pin sym hs hr us ur)).mpr vr


theorem shared_name (sym : ∀ x y, Q x y → Q y x)
    (ts : SharedColumn Q e a t s) (sr : Contact.Row Q s r) : SharedColumn Q e a t r :=
  ⟨fun k kt => frame_direction.mpr (am_along (frame_direction.mp (ts.1 k kt)) sr),
    fun z i ri => ts.2.1 z i ((sr i).mpr ri),
    fun x u xu xt => (rw_column sym sr).mp (ts.2.2 x u xu xt)⟩


theorem shared_send (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q e a) :
    Transmits Q (ContactPath Q e a) (SharedColumn Q e a) :=
  ⟨h.1,shared_column sym h,fun p => ⟨fun k => (p.1 k).mp,inward_blank p⟩,
    fun p => ⟨p.1,p.2.1⟩,fun l r => r.2.2 _ _ l⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSharedInverse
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

/-- The shared tests for two comparisons give two pairs of forward
    relations. If their composite returns the mark, propagate this
    equality. One preimage of the mark allows the opposite order.
    This proves coverage, direction reflection and contact reflection. -/
theorem shared_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (p : KeepsShared Q e a) (q : KeepsShared Q e c)
    (ue : ContactPath Q e a u e) (ei : ContactPath Q e a e i)
    (ij : ContactPath Q e c i j) (je : ContactPath Q e c j e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  let P := ContactPath Q e c
  let R := SharedColumn Q e c
  let A (x z : X) := ∃ y, P x y ∧ P y z
  let B (x z : X) := ∃ y, R x y ∧ R y z
  have m := shared_send sym p
  have n : Transmits Q A B := inward_chain (shared_send sym q) (shared_send sym q)
  have back := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  obtain ⟨v,r,er,rv⟩ := n.1 e
  have uv := back.1 ⟨e,ue,r,er,rv⟩
  have eu : A e u := ⟨r,er,inward_name rv (fun t => (uv t).symm)⟩
  have forth := inward_both sym loop (b:=a) m.1 (inward_chain n m) ⟨u,eu,ue⟩
  refine ⟨⟨m.1,?_,fun h => h.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,rs⟩ := m.1 r
    exact ⟨r,inward_name rs (fun t => (forth.1 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x
    obtain ⟨r,xr⟩ := n.2.1 x
    obtain ⟨s,rs⟩ := m.2.1 r
    exact ⟨r,shared_name sym rs (fun t => (forth.2 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    have kz := (n.2.2.2.1 yz).1 k ky
    exact frame_direction.mpr (am_along (frame_direction.mp kz)
      (am_rev (back.2 ⟨y,xy,yz⟩)))
  intro x y r s xr ys
  refine ⟨m.2.2.2.2 xr ys,?_⟩
  intro rs
  obtain ⟨i,ri⟩ := n.1 r
  obtain ⟨j,sj⟩ := n.2.1 s
  have xj := (back.1 ⟨r,xr,ri⟩ j).mpr (n.2.2.2.2 ri sj rs)
  exact sym _ _ ((back.2 ⟨s,ys,sj⟩ x).mpr (sym _ _ xj))


/-- Every comparison used to witness the single-sided unit test
    thus has a genuine partner, constructed from the first slot. -/
theorem shared_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → SharedReturn Q e x)
    (p : KeepsShared Q e a) (ue : ContactPath Q e a u e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  obtain ⟨i,ei⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨_,_,q,ij,je⟩
  · obtain ⟨v,_,iv,_⟩ := p.2 e e e i i loop loop ei ei
    exact (z v iv).elim
  exact shared_inverse sym loop p q ue ei ij je

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSharedAxis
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

/-- A paired forward comparison always passes the two-row test.
    This implication needs neither symmetry nor a unit contact. -/
theorem shared_forget (p : SendsContacts Q e a b) : KeepsShared Q e a := by
  constructor
  · intro x
    obtain ⟨u,_,xu,_⟩ := p.1 x
    exact ⟨u,xu⟩
  intro x y t u v xt yt xu yv
  obtain ⟨_,s,_,ts⟩ := p.1 t
  exact ⟨s,fun k => (ts.1 k).mp,p.2 _ _ _ _ xu ts xt,p.2 _ _ _ _ yv ts yt⟩


/-- The comparison parameter need not have been named canonically.
    Use the actual images of e in the two recovered slots. -/
theorem shared_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ↔
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) := by
  constructor
  · intro axis x ex
    rcases axis x ex with z|⟨a,u,p,xu,ue⟩
    · exact .inl z
    have pair := shared_pair sym loop axis p ue
    obtain ⟨i,ei⟩ := pair.1.1 e
    obtain ⟨j,ej⟩ := pair.2.1.1 e
    have cover (t : X) : ContactPath Q e e t t := by
      obtain ⟨_,h⟩ := p.1 t
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h
    have r := incidence_return.mpr (incidence_pair sym cover pair ei ej)
    exact .inr ⟨i,j,u,⟨r.1,fun l m n k h g => (r.2.2 l m n k h g).mp⟩,
      incidence_lift pair ei xu (cover x),incidence_lift pair ei ue (cover u)⟩
  intro axis x ex
  rcases axis x ex with z|⟨a,_,u,p,xu,ue⟩
  · exact .inl z
  exact .inr ⟨a,u,shared_forget p,xu,ue⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceOperations
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type}

/-- A nonzero multiplier is the image of the reference. A blank
    multiplier returns a blank. This acts on arbitrary points. -/
def PathMul (Q : X → X → Prop) (e a x y : X) :=
  ((∀ t, ¬ Q a t) ∧ (∀ t, ¬ Q y t)) ∨
    (ContactPath Q e a e a ∧ ContactPath Q e a x y)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceBlank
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

/-- One output at e suffices to construct the blank. We do not
    require the perpendicular test to reflect a blank output. -/
theorem incidence_blank (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (ej : PathTurn Q f e e j) : ∃ o, Origin Q o := by
  obtain ⟨o,eo,jo⟩ := step_project total j
  refine ⟨o,?_⟩
  rcases incidence_reach axis eo with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
  exact (ej.1 v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim


/-- Direction recovery at the two marks forces the intermediate
    point of a blank evaluation to meet e while missing f. -/
theorem incidence_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (other : ∀ x, Contact.A Q f x → PathAxis Q f x)
    (zero : Origin Q o) (step : LocalStep Q e f o r) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := step
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have zb : Origin Q b := by
    rcases incidence_reach other fb with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,dv⟩ := p.2.1.1 d
    have dt := (p.2.1.2.2 dv d).mp (.inl (fun _ => Iff.rfl))
    exact (za v ((ab v dt).mpr ((p.2.2 h dv).mp (sym _ _ df)))).elim
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩


/-- Blank reflection on the second direction is forced. Neither
    point recognition nor preservation under the step is used. -/
theorem incidence_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (other : ∀ x, Contact.A Q f x → PathAxis Q f x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,step⟩ := total o
  obtain ⟨w,we,fw⟩ := incidence_middle sym loop axis other zero step
  rcases incidence_reach other fx with z|⟨H,G,p,h⟩
  · exact z
  obtain ⟨i,fi⟩ := p.2.1.1 f
  obtain ⟨v,uv⟩ := p.2.1.1 u
  have q := sc_swap sym (repeat_paired.mp p)
  have vw := (xu.2 f w ff we fw G H (repeat_paired.mpr q) v i uv fi).mpr
    (sym _ _ ((p.2.2 h fi).mp ff))
  exact ((sc_origin q uv).mp zu w vw).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceCriterion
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

/-- All diagonal contacts of a normalized solution regenerate
    their directions using point paths. -/
theorem incidence_all (s : rax_solution Q e K L) (loop : Q e e) (i : X) (ii : Q i i) :
    ∀ x, Contact.A Q i x ↔ PathAxis Q i x := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨units,_⟩ := shear_tables (shear_supply w loop) (.inl (cancel_point s))
  obtain ⟨_,_,r⟩ := (units i).mpr ii
  exact incidence_axis r ii


/-- First-order characterization in the contact relation. All the
    quantifiers on the right range over points. No function or
    relation witness is supplied. Both tests use the same f. -/
theorem incidence_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ (∀ x, Contact.A Q e x ↔ PathAxis Q e x) ∧
    ∃ f, Q f f ∧ (∀ x, Contact.A Q f x ↔ PathAxis Q f x) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  constructor
  · rintro ⟨loop,K,L,s⟩
    obtain ⟨point,sym,_,_,f,ff,total,forward,one,_⟩ :=
      cancel_criterion.mp ⟨loop,K,L,s⟩
    have axis := incidence_axis s loop
    refine ⟨point,sym,loop,axis,f,ff,incidence_all s loop f ff,?_,forward⟩
    intro x
    obtain ⟨u,xu⟩ := total x
    obtain ⟨v,xv⟩ := one x
    exact ⟨u,v,xu,(incidence_turn sym loop (fun i => (axis i).mp)).mp xv⟩
  rintro ⟨point,sym,loop,left,f,ff,right,each,forward⟩
  have axis := fun i => (left i).mp
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  obtain ⟨_,j,_,ej⟩ := each e
  refine cancel_criterion.mpr ⟨point,sym,loop,incidence_roots axis,
    f,ff,total,forward,?_,fun _ _ => incidence_reflect sym loop ff axis
      (fun i => (right i).mp) total ej⟩
  intro x
  obtain ⟨_,v,_,xv⟩ := each x
  exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceValue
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

/-- A solved table also extends the local path at a mark on the
    presentation without diagonal contacts. -/
theorem incidence_image (w : rw_marked Q e o f M D P) (ea : ContactPath Q e a e a) :
    ∃ b, PathReturn Q e a b := by
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  have na : ¬ Origin Q a := by
    intro z
    rcases ea.2 with ⟨zero,_⟩|⟨_,_,⟨_,_,s,_,_,_,h,_⟩,_⟩
    · exact ne zero
    exact z s h
  obtain ⟨_,_,p,hit⟩ := rsl_orbit w ne na (frame_direction.mp
    ((ea.1 e).mp (.inl (fun _ => Iff.rfl))))
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact ⟨b,incidence_return.mpr
    (incidence_pair w.1 (incidence_identity w) (repeat_paired.mpr p) hit eb)⟩


theorem incidence_read (w : rw_marked Q e o f M D P) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v :=
  incidence_compare (incidence_identity w) (fun _ => incidence_image w)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHInwardBlank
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

/-- A comparison with a blank is enough. When k is live, every
    name in its direction which reads as blank at k is blank. -/
theorem inward_visible (w : rw_marked Q e o f M D P)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i := by
  intro k x t z kt kx zero m i xi
  have nk : ¬ Origin Q k := fun h => h t kt
  obtain ⟨_,_,p,h⟩ := rsl_orbit w nk (fun z => z i xi) (frame_direction.mp kx)
  apply cancel_diagonal w.1 zero point x xi
  apply (spin_quiet w.1).mpr
  intro j xj hit
  have jk := ((repeat_paired.mpr p).1.2.2 h j).mpr (local_incidence xj)
  obtain ⟨_,_,q,g⟩ := rsl_orbit w nk (fun z => z x (w.1 _ _ hit))
    (frame_direction.mp (local_incidence jk))
  exact zero j (w.1 _ _ (((incidence_read w).mpr m _ _ (repeat_paired.mpr q) j j g g).mp
    (w.1 _ _ hit)))


/-- Recognition of arbitrary points follows from the diagonal case
    of blank detection. No field or recovered geometry occurs here. -/
theorem inward_point (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  apply (self_point_iff zero).mpr
  intro k silent t kt
  refine detect k k t o kt (.inl (fun _ => Iff.rfl)) zero ?_ t kt
  intro a i j _ ki _
  exact ⟨fun h => (silent i ((ki.1 k).mp (.inl (fun _ => Iff.rfl))) (sym _ _ h)).elim,
    fun h => (zero j (sym _ _ h)).elim⟩


/-- For any self-contacting point, an unreachable live name in its
    direction would give the same comparison as a blank. -/
theorem inward_access (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (zero : Origin Q o) (ff : Q f f)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply detect f t f o ff ft zero
  apply (incidence_match sym loop axis).mp
  intro H G h i j fi _
  refine ⟨?_,fun hit => (zero j (sym _ _ hit)).elim⟩
  intro it
  have p := repeat_paired.mp h
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  have bf := (p.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have fb := ge_touch bf ff (sym _ _ ((p.2.2 fi bt).mpr it))
  obtain ⟨g,fg⟩ := p.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym p)
  exact (miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym p) fg bt fb)⟩).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHInwardReflect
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

/-- In the diagram at the blank, the two projections are both
    blank. The second follows from visibility, without testing a
    second direction for two-step returns. -/
theorem inward_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i)
    (zero : Origin Q o) (step : LocalStep Q e f o r) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := step
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have reach := inward_access sym loop axis zero ff detect
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩


/-- Read the perpendicular test against the single contact from
    the blank diagram. A blank output then detects a blank input. -/
theorem inward_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,step⟩ := total o
  obtain ⟨w,we,fw⟩ := inward_middle sym loop ff axis detect zero step
  apply detect f x f u ff fx zu
  apply (incidence_match sym loop axis).mp
  intro H G p i j fi _
  obtain ⟨v,uv⟩ := p.1.1 u
  have z := (sc_origin (repeat_paired.mp p) uv).mp zu
  have test := xu.2 f w ff we fw H G p v i uv fi
  exact ⟨fun ix => (z w (test.mpr ix)).elim,fun ju => (zu j (sym _ _ ju)).elim⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSharedVisible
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

/-- Only the second direction needs to be tested for visibility.
    The test uses neither a blank name nor arbitrary cell comparison. -/
theorem shared_access (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply see t ft
  intro a i ea fi it
  obtain ⟨_,r⟩ := incidence_extend sym loop axis ea
  have p := repeat_paired.mp (incidence_return.mp r)
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  have bf := (p.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have fb := ge_touch bf ff (sym _ _ ((p.2.2 fi bt).mpr it))
  obtain ⟨g,fg⟩ := p.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym p)
  exact miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym p) fg bt fb)⟩


/-- Projection of the perpendicular answer at the unit produces a
    blank. In its local diagram the first projection is blank by the
    unit comparison, the second by visibility at f alone. -/
theorem shared_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := total o
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have zb := blank_axis_zero sym (shared_access sym loop ff axis see) df fb
    ((spin_quiet sym).mpr (fun t dt bt => za t ((ab t dt).mpr bt)))
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩


/-- The perpendicular output cannot be blank on a live input in
    the second direction. The unit column point law is unused. -/
theorem shared_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨w,we,fw⟩ := shared_middle sym loop ff axis see total ej
  apply see x fx
  intro a i ea fi ix
  obtain ⟨_,r⟩ := incidence_extend sym loop axis ea
  obtain ⟨v,_,uv,_⟩ := r.1 u
  have test := xu.2 f w ff we fw _ _ (incidence_return.mp r) v i uv fi
  exact inward_blank uv zu w (test.mpr ix)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSharedMotion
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

/-- Only point recognition at a contact with e is used. Test
    that implication at the blank to exclude a silent diagonal. -/
theorem shared_diagonal (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (point : ∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) :
    ∀ k, Q k e → ¬ sx_quiet Q k k := by
  intro k ke quiet
  have same := (point k o ke).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),fun t kt =>
    ⟨fun hit => (zero t hit).elim,fun hit => ((spin_quiet sym).mp quiet t kt hit).elim⟩⟩
  exact zero e ((same e).mpr ke)


/-- Construct the global motion at the very same e and f. Its
    graph is exactly the local perpendicular test. Every output has
    a predecessor, and three applications give the inverse. -/
theorem shared_motion (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    (∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨sym,loop,reach,point,ff,see,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp ((shared_axis sym loop).mp reach)
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  have one (x : X) : ∃ u, TestAt Q f e x u := by
    obtain ⟨_,v,_,xv⟩ := each x
    exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩
  obtain ⟨_,j,_,ej⟩ := each e
  obtain ⟨_,zero⟩ := incidence_blank loop axis total ej
  have back (x u : X) := shared_reflect (x:=x) (u:=u) sym loop ff axis see total ej
  have roots := incidence_roots axis
  obtain ⟨run,_⟩ := cancel_start sym loop ff roots total one back
  obtain ⟨fe,_,_,_,eq⟩ := cancel_recover sym loop ff total forward one back run zero
    (shared_diagonal sym zero point)
  have small := (blank_flow sym).mpr (cancel_global sym loop run zero ff fe one back eq)
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq small
  have turn (x y : X) : TestAt Q f e x y ↔ PathTurn Q f e x y :=
    incidence_turn sym loop axis
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,(turn _ _).mp across,?_,eq,spin_blank sym loop run eq fe⟩
  · exact fun x => (rot.1.left x).imp (fun _ => (turn _ _).mp)
  · exact fun y => (rot.1.right y).imp (fun _ => (turn _ _).mp)
  · intro x y u v xu yv
    exact rot.1.edge ((turn _ _).mpr xu) ((turn _ _).mpr yv)
  · exact fun x y xy => rot.2 x y ((turn _ _).mpr xy)
  intro x y
  refine (turn x y).symm.trans ((blank_inverse sym loop ff roots eq small x y).trans ?_)
  exact exists_congr fun z => exists_congr fun u =>
    and_congr (turn y z) (and_congr (turn z u) (turn u x))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHInwardCriterion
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

/-- Recover the solution from forward comparisons. Blank detection
    supplies point recognition and the missing reflection on f. -/
theorem inward_solve (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    Q e e ∧ ∃ K L, rax_solution Q e K L := by
  obtain ⟨sym,loop,back,detect,f,ff,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp back
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  obtain ⟨_,j,_,ej⟩ := each e
  obtain ⟨_,zero⟩ := incidence_blank loop axis total ej
  refine cancel_criterion.mpr ⟨inward_point sym zero detect,sym,loop,incidence_roots axis,
    f,ff,total,forward,?_,fun _ _ => inward_reflect sym loop ff axis detect total ej⟩
  intro x
  obtain ⟨_,v,_,xv⟩ := each x
  exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩


/-- Exactly one unit direction needs a two-step test. The
    perpendicular output is tested locally at the same f used in
    the displacement. Its global motion laws are conclusions. -/
theorem inward_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨?_,inward_solve⟩
  rintro ⟨loop,K,L,s⟩
  obtain ⟨point,sym,_,axis,f,ff,_,each,forward⟩ := incidence_criterion.mp ⟨loop,K,L,s⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨sym,loop,(inward_axis sym loop).mpr (fun _ => (axis _).mp),
    inward_visible w point,f,ff,each,forward⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSharedCriterion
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

/-- Recover all point recognition using the unit column, visibility
    in just the other direction and the two local output tests. -/
theorem shared_solve (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    Q e e ∧ ∃ K L, rax_solution Q e K L := by
  obtain ⟨sym,loop,reach,point,f,ff,see,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp ((shared_axis sym loop).mp reach)
  obtain ⟨rot,fe,_,eq,_,zero,_⟩ := shared_motion
    ⟨sym,loop,reach,point,ff,see,each,forward⟩
  exact contact_direction_iff.mp (lift_column
    ⟨sym,loop,incidence_roots axis,_,f,rot,fe,eq⟩
    (fun k ke h => shared_diagonal sym zero point k ke ((spin_quiet sym).mpr h)))


/-- Only one slot appears in the return test. There is no
    assumption of detection at every live direction. -/
theorem shared_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨?_,shared_solve⟩
  intro sol
  have point := (cancel_criterion.mp sol).1
  obtain ⟨sym,loop,reach,detect,f,ff,each,forward⟩ := inward_criterion.mp sol
  obtain ⟨_,K,L,s⟩ := sol
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  refine ⟨sym,loop,(shared_axis sym loop).mpr reach,fun k x _ => point k x,
    f,ff,?_,each,forward⟩
  intro x fx miss
  apply detect f x f o ff fx zero
  intro a i j ea fi _
  exact ⟨fun hit => (miss a i ea fi hit).elim,fun hit => (zero j (sym _ _ hit)).elim⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHNormalizePath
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

/-- Normalize a live point against a live reference in its direction.
    One path is requested. Its output is its own starting mark.
    The comparison stays in its own direction. Its target must
    contact k. Its membership in A_k follows later. -/
def Normalizes (Q : X → X → Prop) :=
  ∀ k x, Contact.A Q k x → (∃ t, Q k t) → (∃ t, Q x t) →
    ∃ a v, Contact.A Q a v ∧ Q k v ∧ KeepsShared Q a v ∧ ContactPath Q a v x a


/-- Propagate a known row across a single shared contact. Only
    forward transmission is used, including for the second slot. -/
theorem normalize_pin (sym : ∀ x y, Q x y → Q y x) (m : Transmits Q H G)
    (ei : H e i) (ia : Contact.Row Q i a) (xu : H x u)
    (h : SharedContact Q e a x v) : Contact.Row Q u v := by
  obtain ⟨xv,t,s,et,xt,ts,ha,hv⟩ := h
  obtain ⟨b,tb⟩ := m.2.1 t
  have sb := ge_touch (frame_direction.mp ((m.2.2.2.1 tb).1 s (local_incidence ts)))
    (sym _ _ ha) (sym _ _ ((ia b).mp (m.2.2.2.2 ei tb et)))
  have vu := (m.2.2.1 xu).1 v (local_incidence xv)
  exact ge_touch (frame_direction.mp (local_incidence vu))
    ((rw_column sym sb).mpr (m.2.2.2.2 xu tb xt)) hv


/-- Read the shared test from the other end. -/
theorem normalize_flip (h : SharedContact Q e a x v) (ea : Contact.A Q e a) :
    SharedContact Q x v e a := by
  obtain ⟨_,t,s,et,xt,ts,as',vs⟩ := h
  exact ⟨ea,t,s,xt,et,ts,vs,as'⟩


/-- The missing second use of the same comparison is forced.
    Read both shared contacts backwards from the specified output. -/
theorem normalize_second (sym : ∀ x y, Q x y → Q y x)
    (p : KeepsShared Q a v) (xa : ContactPath Q a v x a)
    (av : Contact.A Q a v) (xt : Q x t) : ContactPath Q a v a v := by
  have m := shared_send sym p
  obtain ⟨u,au⟩ := m.1 a
  rcases xa.2 with ⟨z,_⟩|⟨b,c,l,r⟩
  · exact (z t xt).elim
  obtain ⟨j,bj⟩ := m.1 b
  have jc := normalize_pin sym m xa (fun _ => Iff.rfl) bj (normalize_flip r l.1)
  exact inward_name au (normalize_pin sym m bj jc au (normalize_flip l av))


/-- If an input has a live endpoint on its own direction, any
    normalization there has that endpoint as the second output. -/
theorem normalize_loop (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ a v, Contact.Row Q v e ∧ KeepsShared Q a v ∧ ContactPath Q a v x a ∧ ContactPath Q a v a e := by
  obtain ⟨a,v,av,hit,h,xa⟩ := p e x ex ⟨e,loop⟩ ⟨t,xt⟩
  have step := normalize_second sym h xa av xt
  have ev := (step.1 e).mp ((xa.1 e).mp ex)
  have ve := ge_touch (frame_direction.mp (local_incidence ev)) (sym _ _ hit) loop
  exact ⟨a,v,ve,h,xa,inward_name step ve⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHNormalizeRebase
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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHNormalizeDirection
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

/-- Normalizing a live reference against itself gives an intrinsic
    contact on its own direction, unique as a row. -/
theorem normalize_target (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) : ∃ v, Q k v ∧ (∀ i, Contact.A Q i k ↔ Contact.A Q i v) ∧
    ∀ w, Contact.A Q k w → Q k w → Contact.Row Q v w := by
  obtain ⟨a,v,av,hit,h,ka⟩ := p k k (.inl (fun _ => Iff.rfl)) ⟨t,kt⟩ ⟨t,kt⟩
  have step := normalize_second sym h ka av kt
  have change (i : X) := (ka.1 i).trans (step.1 i)
  exact ⟨v,hit,change,fun w kw hw =>
    ge_touch (frame_direction.mp (local_incidence ((change w).mp (local_incidence kw))))
      (sym _ _ hit) (sym _ _ hw)⟩


/-- Apply the rule once on a live pair. The output is automatically
    normalized to the unique target, with identical direction tests
    on every point of the route. The converse reads the route back. -/
theorem normalize_direction (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) (xs : Q x s) :
    Contact.A Q k x ↔ ∃ a v, Contact.A Q k v ∧ Q k v ∧ KeepsShared Q a v ∧
      ContactPath Q a v x a ∧ ContactPath Q a v a v ∧
      ∀ i, Contact.A Q i k ↔ Contact.A Q i x := by
  constructor
  · intro kx
    obtain ⟨u,_,same,only⟩ := normalize_target sym p kt
    obtain ⟨a,v,av,hit,h,xa⟩ := p k x kx ⟨t,kt⟩ ⟨s,xs⟩
    have step := normalize_second sym h xa av xs
    have kv := (step.1 k).mp ((xa.1 k).mp kx)
    have row := only v kv hit
    have uv (i : X) : Contact.A Q i u ↔ Contact.A Q i v :=
      ⟨fun g => frame_direction.mpr (am_along (frame_direction.mp g) row),
       fun g => frame_direction.mpr (am_along (frame_direction.mp g) (am_rev row))⟩
    exact ⟨a,v,kv,hit,h,xa,step,fun i =>
      ((same i).trans (uv i)).trans ((xa.1 i).trans (step.1 i)).symm⟩
  rintro ⟨_,_,kv,_,_,xa,av,_⟩
  exact (xa.1 k).mpr ((av.1 k).mpr kv)


/-- The boxed point law follows for all names, including blanks.
    No choice of unit, second direction, step or turn is used. -/
theorem normalize_point (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨row|apart,same⟩
  · exact row
  have z : Origin Q k := by
    intro t kt
    obtain ⟨v,kv,dir,_⟩ := normalize_target sym p kt
    have along := (dir k).mp (.inl (fun _ => Iff.rfl))
    exact apart ⟨v,kv,(same v along).mpr kv⟩
  exact fun t => same t (.inr (fun ⟨i,ki,_⟩ => z i ki))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoPath
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Change only the name of the reference image. -/
theorem echo_name (r : Contact.Row Q v w) :
    ContactPath Q a v x u → ContactPath Q a w x u := by
  rintro ⟨dirs,zero|⟨z,b,⟨zb,t,s,at',zt,ts,vs,bs⟩,next⟩⟩
  · exact ⟨dirs,.inl zero⟩
  exact ⟨dirs,.inr ⟨z,b,⟨zb,t,s,at',zt,ts,(r s).mp vs,bs⟩,next⟩⟩


theorem echo_change (r : Contact.Row Q v w) (p : KeepsShared Q a v) : KeepsShared Q a w := by
  have back : Contact.Row Q w v := fun i => (r i).symm
  exact ⟨fun x => (p.1 x).imp (fun _ h => echo_name r h),
    fun x y t u j xt yt xu yj => p.2 x y t u j xt yt (echo_name back xu) (echo_name back yj)⟩


/-- Return to any live reference. Use its intrinsic contact as
    the old reference so that the new target is the original row.
    This does not require a self-contact at either point. -/
theorem echo_path (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∃ a, KeepsShared Q a e ∧ ContactPath Q a e x a ∧ ContactPath Q a e a e := by
  obtain ⟨k,ek,dirs,_⟩ := normalize_target sym p et
  have kx := local_incidence ((dirs x).mp (local_incidence ex))
  have ke := sym _ _ ek
  obtain ⟨a,v,av,kv,h,xa⟩ := p k x kx ⟨e,ke⟩ ⟨s,xs⟩
  have step := normalize_second sym h xa av xs
  have ev := (step.1 e).mp ((xa.1 e).mp ex)
  have ve : Contact.Row Q v e := ge_touch (frame_direction.mp (local_incidence ev)) (sym _ _ kv) ek
  exact ⟨a,echo_change ve h,echo_name ve xa,echo_name ve (inward_name step ve)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoContact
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

/-- Re-read a contact in reverse order through a single representative v.
    It must represent the reading of x at k and accept the same
    comparison test from every live point of the direction. -/
def EchoContact (Q : X → X → Prop) (k x : X) :=
  ∃ v, Q v k ∧ Contact.Agree Q k x v ∧
    ∀ y, Contact.A Q k y → (∃ t, Q y t) →
      ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v y a


/-- This implication needs no law on Q. -/
theorem echo_reverse (h : EchoContact Q k x) : Q x k := by
  obtain ⟨v,vk,read,_⟩ := h
  exact (read k (.inl (fun _ => Iff.rfl))).mpr vk


theorem echo_symmetry (r : ∀ k x, Q k x → EchoContact Q k x) :
    ∀ k x, Q k x → Q x k := fun k x hit => echo_reverse (r k x hit)


theorem echo_normal (r : ∀ k x, Q k x → EchoContact Q k x) : Normalizes Q := by
  rintro k y ky ⟨x,kx⟩ live
  obtain ⟨v,vk,_,gen⟩ := r k x kx
  obtain ⟨a,av,p,ya⟩ := gen y ky live
  exact ⟨a,v,av,echo_symmetry r v k vk,p,ya⟩


/-- The same representative works for the whole contact row.
    Its own direction is forced by the return and it is unique on rows. -/
theorem echo_row (sym : ∀ k x, Q k x → Q x k) (p : Normalizes Q) (kt : Q k t) :
    ∃ v, Q v k ∧ Contact.A Q k v ∧
      (∀ x, Q k x ↔ Contact.Agree Q k x v) ∧
      (∀ w, Contact.A Q k w → Q w k → Contact.Row Q v w) ∧
      ∀ y, Contact.A Q k y → (∃ t, Q y t) →
        ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v y a := by
  obtain ⟨v,kv,dirs,only⟩ := normalize_target sym p kt
  have vk := sym _ _ kv
  refine ⟨v,vk,(dirs k).mp (.inl (fun _ => Iff.rfl)),?_,
    fun w kw wk => only w kw (sym _ _ wk),?_⟩
  · intro x
    exact ⟨fun kx => (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ kx) vk),
      fun h => sym _ _ ((h k (.inl (fun _ => Iff.rfl))).mpr vk)⟩
  rintro y ky ⟨t,yt⟩
  obtain ⟨a,h,ya,av⟩ := echo_path sym p vk (local_incidence ((dirs y).mp (local_incidence ky))) yt
  exact ⟨a,(av.1 a).mp (.inl (fun _ => Iff.rfl)),h,ya⟩


/-- Preserving each positive contact already recovers the full
    equality of the two contact tables. -/
theorem echo_contact :
    ((∀ x y, Q x y → Q y x) ∧ Normalizes Q) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) := by
  constructor
  · rintro ⟨sym,p⟩ k x
    refine ⟨fun kx => ?_,fun h => sym _ _ (echo_reverse h)⟩
    obtain ⟨v,vk,_,read,_,gen⟩ := echo_row sym p kx
    exact ⟨v,vk,(read x).mp kx,gen⟩
  intro h
  have r := fun k x => (h k x).mp
  exact ⟨echo_symmetry r,echo_normal r⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoLive
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single live reference suffices to classify every row. -/
theorem echo_cover (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) : ContactPath Q e e x x := by
  obtain ⟨a,h,ea,ae⟩ := echo_path sym p et (.inl (fun _ => Iff.rfl)) et
  have m := shared_send sym h
  obtain ⟨u,xu⟩ := m.1 x
  obtain ⟨v,uv⟩ := m.1 u
  have xv := inward_fixed sym h.1 (inward_chain m m) ⟨e,ae,ea⟩
    (fun _ => Iff.rfl) (show ∃ i, ContactPath Q a e x i ∧ ContactPath Q a e i v from ⟨u,xu,uv⟩)
  exact normalize_route (inward_name uv (fun i => (xv i).symm)) (fun _ => Iff.rfl)


theorem echo_cases (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) : Origin Q x ∨ ∃ u, Q x u := by
  rcases (echo_cover sym p et x).2 with ⟨z,_⟩|⟨_,_,_,_,s,_,_,xs,_⟩
  · exact .inl z
  exact .inr ⟨s,xs⟩


/-- Use the first slot at an actual contact of x to pin the second
    slot. No diagonal value of the reference is used. -/
theorem echo_fixed (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (m : Transmits Q H G) (ee : H e e) :
    (∀ {x u}, H x u → Contact.Row Q x u) ∧ (∀ {x u}, G x u → Contact.Row Q x u) := by
  have first {x u} (h : H x u) := inward_fixed sym (b:=e)
    (fun i => ⟨i,echo_cover sym p et i⟩) m ee (fun _ => Iff.rfl) h
  refine ⟨first,?_⟩
  intro x u xu
  rcases echo_cases sym p et x with z|⟨i,xi⟩
  · have zu := (m.2.2.2.1 xu).2 z
    exact fun j => ⟨fun h => (z j h).elim,fun h => (zu j h).elim⟩
  obtain ⟨j,ij⟩ := m.1 i
  have iu := (first ij u).mpr (m.2.2.2.2 ij xu (sym _ _ xi))
  exact ge_touch (frame_direction.mp ((m.2.2.2.1 xu).1 x (.inl (fun _ => Iff.rfl)))) xi (sym _ _ iu)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoPair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Run the inverse composite at the image i, which need only have
    a contact. Neither a preimage of e nor a diagonal is supplied. -/
theorem echo_pair (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (h : KeepsShared Q e a) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  have m := shared_send sym h
  obtain ⟨i,ei⟩ := h.1 e
  obtain ⟨s,_,is',_⟩ := h.2 e e t i i et et ei ei
  have ex := (ei.1 e).mp (.inl (fun _ => Iff.rfl))
  obtain ⟨j,q,ij,je⟩ := echo_path sym p et ex is'
  have n := inward_chain (shared_send sym q) (shared_send sym q)
  have back := echo_fixed sym p et (inward_chain m n) ⟨i,ei,j,ij,je⟩
  have forth := echo_fixed sym p is' (inward_chain n m) ⟨e,⟨j,ij,je⟩,ei⟩
  refine ⟨⟨m.1,?_,fun r => r.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,rs⟩ := m.1 r
    exact ⟨r,inward_name rs (fun t => (forth.1 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x
    obtain ⟨r,xr⟩ := n.2.1 x
    obtain ⟨s,rs⟩ := m.2.1 r
    exact ⟨r,shared_name sym rs (fun t => (forth.2 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    have kz := (n.2.2.2.1 yz).1 k ky
    exact frame_direction.mpr (am_along (frame_direction.mp kz)
      (am_rev (back.2 ⟨y,xy,yz⟩)))
  intro x y r s xr ys
  refine ⟨m.2.2.2.2 xr ys,?_⟩
  intro rs
  obtain ⟨u,ru⟩ := n.1 r
  obtain ⟨v,sv⟩ := n.2.1 s
  have xv := (back.1 ⟨r,xr,ru⟩ v).mpr (n.2.2.2.2 ru sv rs)
  exact sym _ _ ((back.2 ⟨s,ys,sv⟩ x).mpr (sym _ _ xv))


/-- A live direction consists exactly of the blanks and the points
    obtainable by two applications of the same comparison. -/
theorem echo_orbit (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) :
    Contact.A Q e x ↔ Origin Q x ∨
    ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i x := by
  constructor
  · intro ex
    rcases echo_cases sym p et x with z|⟨s,xs⟩
    · exact .inl z
    obtain ⟨a,h,xa,ae⟩ := echo_path sym p et ex xs
    obtain ⟨b,ab⟩ := h.1 a
    rcases ab.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
    · exact (inward_blank ae z t et).elim
    have pair := repeat_paired.mp (echo_pair sym p aj h)
    exact .inr ⟨_,_,a,rb_shift_back pair,ae,xa⟩
  rintro (z|⟨_,_,a,q,ea,ax⟩)
  · exact .inr (fun ⟨u,_,xu⟩ => z u xu)
  exact frame_direction.mpr ((q.1.2.2 ax e).mp ((q.1.2.2 ea e).mp am_unit))


theorem echo_move (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∃ H G, sc_pair Q H G ∧ H e x := by
  obtain ⟨_,_,i,q,ei,ix⟩ := ((echo_orbit sym p et x).mp ex).resolve_left (fun z => z s xs)
  exact ⟨_,_,sc_join q q,i,ei,ix⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoAxes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two live points on one direction have exactly the same
    directions. This includes repeated names. -/
theorem echo_line (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∀ i, Contact.A Q e i ↔ Contact.A Q x i := by
  obtain ⟨_,_,_,_,_,_,_,d⟩ := (normalize_direction sym p et xs).mp ex
  exact fun i => ⟨fun h => local_incidence ((d i).mp (local_incidence h)),
    fun h => local_incidence ((d i).mpr (local_incidence h))⟩


/-- The one comparison at e forces every point on the first
    direction to be silent on the entire second direction. -/
theorem echo_quiet (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) : ¬ Q a b := by
  intro ab
  obtain ⟨_,_,q,h⟩ := echo_move sym p et ea ab
  obtain ⟨i,ib⟩ := q.2.1.2.1 b
  exact fe i (frame_direction.mpr ((q.2.1.2.2 ib f).mpr (frame_direction.mp fb))) ((q.2.2 h ib).mpr ab)


/-- A live point of one direction is outside the other. -/
theorem echo_off (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (as' : Q a s) (bu : Q b u) : ¬ Contact.A Q a b := by
  intro ab
  obtain ⟨v,av,dir,_⟩ := normalize_target sym p as'
  have bf := (echo_line sym p as' ab bu f).mpr (local_incidence fb)
  exact echo_quiet sym p et fe ea ((dir f).mp (local_incidence bf)) av

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHNormalizeAxis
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

/-- The return test at every self-contact is forced. Re-index the
    one available path at e and use the derived second step. -/
theorem normalize_shared (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) : ∀ x, Contact.A Q e x → SharedReturn Q e x := by
  intro x ex
  have cover := normalize_cover sym p loop
  rcases (cover x).2 with ⟨z,_⟩|⟨_,_,_,_,t,_,_,xt,_⟩
  · exact .inl z
  obtain ⟨a,v,_,h,xa,ae⟩ := normalize_loop sym p loop ex xt
  obtain ⟨i,ei⟩ := h.1 e
  have eq := normalize_rebase sym cover h ei
  refine .inr ⟨i,a,⟨fun y => (h.1 y).imp (fun u => (eq y u).mpr),?_⟩,
    (eq x a).mpr xa,(eq a e).mpr ae⟩
  intro b c d r s bd cd br cs
  exact h.2 b c d r s bd cd ((eq b r).mp br) ((eq c s).mp cs)


theorem normalize_axis (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (loop : Q e e) :
    ∀ x, Contact.A Q e x → PathAxis Q e x :=
  (inward_axis sym loop).mp ((shared_axis sym loop).mp (normalize_shared sym p loop))


/-- Every contact in the second direction is detected using paths
    anchored at the first. No local displacement or turn enters. -/
theorem normalize_visible (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (ff : Q f f) :
    ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i := by
  intro x fx miss t xt
  rcases incidence_reach (normalize_axis sym p ff) fx with z|⟨_,_,r,h⟩
  · exact z t xt
  have q := repeat_paired.mpr (sc_swap sym (repeat_paired.mp r))
  obtain ⟨a,ea⟩ := q.1.1 e
  obtain ⟨i,fi⟩ := q.1.1 f
  have cover := normalize_cover sym p loop
  exact miss a i (incidence_lift q ea ea (cover e)) (incidence_lift q ea fi (cover f))
    ((q.2.2 fi h).mp ff)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoMatch
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A paired test that keeps one contact in its first slot
    fixes every row. The fixed point need not be a unit. -/
theorem echo_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (r : Contact.Paired Q H G) (xi : H x i) (yj : H y j)
    (xt : Q x t) (it : Q i t) : Contact.Row Q y j := by
  have q := repeat_paired.mp r
  have m : Transmits Q H G :=
    ⟨r.1.1,r.2.1.1,fun h => ⟨fun k => (r.1.2.2 h k).mp,(sc_origin q h).mp⟩,
      fun h => ⟨fun k => (r.2.1.2.2 h k).mp,(sc_origin (sc_swap sym q) h).mp⟩,
      fun h g => (r.2.2 h g).mp⟩
  have row := ge_touch (q.1.aligned xi) xt it
  exact inward_fixed sym (b:=x) (fun u => ⟨u,echo_cover sym p xt u⟩) m xi row yj


theorem echo_hits (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (xt : Q x t) (ys : Q y s) : Contact.Match Q x t y s := by
  intro H G r i j xi yj
  exact ⟨fun it => (echo_pin sym p r xi yj xt it s).mp ys,
    fun js => (echo_pin sym p r yj xi ys js t).mp xt⟩


theorem echo_run (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b) :
    Contact.Reproduce Q e :=
  (lift_square sym ee (fun all => fe e (local_incidence (all f)) ee)).mpr
    (incidence_roots (normalize_axis sym p ee))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactCell
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every point has an image. Each old test has a representative
    retaining its directions and the very same comparison readings. -/
def ExactChange (Q : X → X → Prop) (a v : X) :=
  (∀ x, ∃ u, ContactPath Q a v x u) ∧
  ∀ t, ∃ s, (∀ k, Contact.A Q k t → Contact.A Q k s) ∧
    ∀ x u, ContactPath Q a v x u → PathMatch Q a x t u s


/-- A representative reads the given cell in reverse and agrees
    on the whole direction. Unless blank, it is reached by a
    repeatable comparison from each live input of the direction.
    Only the first step y to a is requested. -/
def ReturnedCell (Q : X → X → Prop) (k x v : X) :=
  Contact.Agree Q k x v ∧ (Q k x ↔ Q v k) ∧
  ((∀ t, ¬ Q v t) ∨ ∀ y s, Contact.A Q k y → Q y s →
    ∃ a, Contact.A Q a v ∧ ContactPath Q a v y a ∧ ExactChange Q a v)


/-- Identity paths exist at the base of any total change. -/
theorem exact_identity (p : ExactChange Q a v) (x : X) : ContactPath Q a a x x := by
  obtain ⟨_,path⟩ := p.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path


/-- Even before symmetry, exact comparison recovers ordinary contact. -/
theorem exact_shared (p : ExactChange Q a v) : KeepsShared Q a v := by
  refine ⟨p.1,?_⟩
  intro x y t u w xt yt xu yw
  obtain ⟨s,dirs,read⟩ := p.2 t
  have id := exact_identity p
  exact ⟨s,dirs,(read x u xu a x u (id a) (id x) (id u)).mp xt,
    (read y w yw a y w (id a) (id y) (id w)).mp yt⟩


/-- Returning only positive entries suffices for the original
    contact equation, including its reverse implication. -/
theorem exact_echo (r : ∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) :
    ∀ k x, Q k x ↔ EchoContact Q k x := by
  have go (k x : X) (kx : Q k x) : EchoContact Q k x := by
    obtain ⟨v,agree,hit,out⟩ := r k x kx
    have vk := hit.mp kx
    have run := out.resolve_left (fun z => z k vk)
    refine ⟨v,vk,agree,?_⟩
    rintro y ky ⟨s,ys⟩
    obtain ⟨a,av,ya,p⟩ := run y s ky ys
    exact ⟨a,av,exact_shared p,ya⟩
  exact echo_contact.mp ⟨echo_symmetry go,echo_normal go⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Agreement with any one live probe of the direction identifies
    the complete reading. -/
theorem echo_read (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (kt : Contact.A Q k t) (xt : Q x t) (yt : Q y t) :
    Contact.Agree Q k x y := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym xt yt)
  exact fun i ki => same i ((echo_line sym p ks kt (sym _ _ xt) i).mp ki)


/-- Transport a contact at k to the probe which reads x.
    Every axis meeting k can serve as the target. -/
theorem echo_project (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (ki : Q k i)
    (read : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) :
    ∃ a, Contact.A Q i a ∧ Contact.Agree Q k x a := by
  rcases read with ⟨t,kt,xt⟩|miss
  · obtain ⟨_,_,q,h⟩ := echo_move sym p ki kt (sym _ _ xt)
    obtain ⟨a,ia⟩ := q.2.1.1 i
    exact ⟨a,frame_direction.mpr ((q.2.1.2.2 ia i).mp am_unit),
      echo_read sym p ki kt xt (sym _ _ ((q.2.2 h ia).mp ki))⟩
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩⟩


/-- No distinguished unit is needed for projection onto one's
    own direction. -/
theorem echo_self (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (ks : Q k s)
    (read : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨v,kv,dir,_⟩ := normalize_target sym p ks
  obtain ⟨a,va,xa⟩ := echo_project sym p zero kv read
  exact ⟨a,local_incidence ((dir a).mpr (local_incidence va)),xa⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Realize two readings at once. The result Z lets the same proof
    handle actual positive witnesses and double negation. -/
theorem echo_cross {Z : Prop} (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (((∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∀ t, Contact.A Q k t → ¬ Q x t) → Z) → Z)
    (join : ∀ a b, ¬ Contact.A Q a b → ((∃ t, Q a t ∧ Q b t) → Z) → Z)
    (x y : X) (next : (∃ z, Contact.Agree Q e x z ∧ Contact.Agree Q f y z) → Z) : Z := by
  apply probe e x
  intro first
  apply probe f y
  intro second
  rcases first with ⟨a,ea,xa⟩|miss
  · rcases second with ⟨b,fb,yb⟩|none
    · apply join a b (echo_off sym p et fe ea fb (sym _ _ xa) (sym _ _ yb))
      rintro ⟨z,az,bz⟩
      exact next ⟨z,echo_read sym p et ea xa (sym _ _ az),echo_read sym p fs fb yb (sym _ _ bz)⟩
    obtain ⟨z,ez,xz⟩ := echo_self sym p zero et (.inl ⟨a,ea,xa⟩)
    exact next ⟨z,xz,fun i fi => ⟨fun h => (none i fi h).elim,
      fun h => (echo_quiet sym p et fe ez fi h).elim⟩⟩
  obtain ⟨z,fz,yz⟩ := echo_self sym p zero fs second
  exact next ⟨z,fun i ei => ⟨fun h => (miss i ei h).elim,
    fun h => (echo_quiet sym p et fe ei fz (sym _ _ h)).elim⟩,yz⟩


/-- Build every vertex of the unit diagram using ordinary projection
    and joint readings. The two marks need only be live and orthogonal. -/
theorem echo_diagram {Z : Prop} (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (((∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∀ t, Contact.A Q k t → ¬ Q x t) → Z) → Z)
    (join : ∀ a b, ¬ Contact.A Q a b → ((∃ t, Q a t ∧ Q b t) → Z) → Z)
    (x : X) (next : (∃ u, LocalStep Q e f x u) → Z) : Z := by
  apply join e f (echo_off sym p et fe (.inl (fun _ => Iff.rfl)) (.inl (fun _ => Iff.rfl)) et fs)
  rintro ⟨d,ed,fd⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  apply probe e x
  intro first
  obtain ⟨a,ea,xa⟩ := echo_self sym p zero et first
  apply probe d a
  intro second
  obtain ⟨b,fb,ab⟩ := echo_project sym p zero df second
  apply echo_cross sym p zero et fs fe probe join d b
  rintro ⟨c,dc,bc⟩
  apply probe d c
  intro third
  obtain ⟨r,er,cr⟩ := echo_project sym p zero de third
  apply echo_cross sym p zero et fs fe probe join r x
  rintro ⟨u,ru,xu⟩
  exact next ⟨u,d,de,df,xu,a,b,c,r,ea,xa,fb,ab,
    (dc e (.inl (fun _ => Iff.rfl))).mp de,bc,er,fun i di => (cr i di).symm,
    fun i ei => (ru i ei).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoStep
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- These two questions concern a single line and a single pair.
    No turn, agreement preservation, diagonal or field is assumed. -/
theorem echo_step (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (x : X) : ∃ u, LocalStep Q e f x u := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  exact echo_diagram sym p zero et fs fe (fun k y go => go (probe k y))
    (fun a b off go => go (join a b off)) x (fun u => u)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoSeparate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- On a single direction any contact with the reference separates
    rows, including the case of a blank. -/
theorem echo_separate (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ik : Q i k) (ix : Contact.A Q i x) (iy : Contact.A Q i y)
    (same : Contact.Agree Q k x y) : Contact.Row Q x y := by
  have hit {a b s} (ia : Contact.A Q i a) (ib : Contact.A Q i b)
      (ab : Contact.Agree Q k a b) (as' : Q a s) : Contact.Row Q a b := by
    obtain ⟨_,_,q,h⟩ := echo_move sym p ik ia as'
    obtain ⟨t,kt⟩ := q.2.1.1 k
    have at' := (q.2.2 h kt).mp ik
    have bt := (ab t (frame_direction.mpr ((q.2.1.2.2 kt k).mp am_unit))).mp at'
    exact ge_touch (frame_direction.mp ((echo_line sym p ik ia as' b).mp ib)) at' bt
  intro s
  exact ⟨fun xs => (hit ix iy same xs s).mp xs,
    fun ys => (hit iy ix (fun i ki => (same i ki).symm) ys s).mp ys⟩


/-- Only the f reading on the unit contact is required to
    separate rows here. No global coordinate injectivity. -/
theorem echo_anchor (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (one : ∀ i j, Q i e → Q j e → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) (exy : Contact.Agree Q e x y)
    (l : LocalAnchor Q e f d x u) (r : LocalAnchor Q e f d y v) :
    Contact.Agree Q e u v := by
  obtain ⟨_,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := l
  obtain ⟨_,i,j,h,z,ei,yi,fj,ij,he,jh,ez,zh,vz⟩ := r
  have ai : Contact.Row Q a i := by
    have read : Contact.Agree Q e a i := fun t et =>
      (xa t et).symm.trans ((exy t et).trans (yi t et))
    obtain ⟨m,em,dirs,_⟩ := normalize_target sym p (sym _ _ de)
    exact echo_separate sym p em ea ei (fun t mt => read t
      (local_incidence ((dirs t).mpr (local_incidence mt))))
  have bj := echo_separate sym p (sym _ _ df) fb fj
    (fun t dt => (ab t dt).symm.trans ((ai t).trans (ij t dt)))
  have ch := one c h ce he (fun t ft => (bc t ft).symm.trans ((bj t).trans (jh t ft)))
  have wz := echo_separate sym p (sym _ _ de) ew ez
    (fun t dt => (wc t dt).trans ((ch t).trans (zh t dt).symm))
  exact fun t et => (uw t et).trans ((wz t).trans (vz t et).symm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoAgreement
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every step preserves the second reading in both directions.
    On the first direction only separation at the unit is needed. -/
theorem echo_agree (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (one : ∀ i j, Q i e → Q j e → Contact.Agree Q f i j → Contact.Row Q i j)
    (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) :
    (Contact.Agree Q e x y → Contact.Agree Q e u v) ∧
    (Contact.Agree Q f x y ↔ Contact.Agree Q f u v) := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨d,de,df,l⟩ := xu
  obtain ⟨c,ce,cf,h⟩ := yv
  have cd := one c d ce de ((frame_directional sym).mpr (rb_shift_meet sym cf df))
  exact ⟨fun same => echo_anchor sym p one de df same l (local_rename cd h),
    ⟨fun eq t ft => (l.1 t ft).symm.trans ((eq t ft).trans (h.1 t ft)),
      fun eq t ft => (l.1 t ft).trans ((eq t ft).trans (h.1 t ft).symm)⟩⟩


/-- Input pairs repeating the same two readings have the same
    two output readings, independently of all intermediate names. -/
theorem echo_unique (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (xu : LocalStep Q e f x u) (xv : LocalStep Q e f x v) : Contact.Row Q u v := by
  have sym := (echo_contact.mpr r).1
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  have h := echo_agree r one xu xv
  exact both u v (h.1 (fun _ _ => Iff.rfl)) (h.2.mp (fun _ _ => Iff.rfl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoOff
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A point silent along the first direction belongs to the second.
    The calculation uses no turn. -/
theorem echo_silent (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (miss : ∀ i, Contact.A Q e i → ¬ Q x i) : Contact.A Q f x := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨b,fb,xb⟩ := echo_self sym p zero fs (probe f x)
  have row := both x b (fun i ei => ⟨fun h => (miss i ei h).elim,
    fun h => (echo_quiet sym p et fe ei fb (sym _ _ h)).elim⟩) xb
  exact frame_direction.mpr (am_along (frame_direction.mp fb) (am_rev row))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagTransfer
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A step from the first axis stays there. Its final first reading
    comes with an axial representative and the second reading is silent. -/
theorem diag_axis (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (ea : Contact.A Q e a) (av : LocalStep Q e f a v) : Contact.A Q e v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,same,_,_,_,w,_,_,_,_,_,_,ew,_,vw⟩ := av
  have row := both v w vw (fun i fi =>
    ⟨fun h => (echo_quiet sym p ee fe ea fi ((same i fi).mpr h)).elim,
      fun h => (echo_quiet sym p ee fe ew fi h).elim⟩)
  exact frame_direction.mpr (am_along (frame_direction.mp ew) (am_rev row))


/-- For an input on the second axis, prescribing the unchanged reading
    and a contact with e already realizes the entire step. -/
theorem diag_unit (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (we : Q w e) (wf : Q w f) (fb : Contact.A Q f b)
    (xe : Q x e) (xb : Contact.Agree Q f x b) : LocalStep Q e f b x := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  refine ⟨w,we,wf,fun t ft => (xb t ft).symm,o,o,e,e,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun _ _ => Iff.rfl,ee,?_,.inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym xe ee)⟩
  · intro t et
    exact ⟨fun h => (echo_quiet sym p ee fe et fb (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  intro t ft
  exact ⟨fun h => (zero t h).elim,fun h => (fe t ft h).elim⟩


/-- If two readings have one axial representative they agree on which
    other points of the first axis can represent them. -/
theorem diag_common (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ke : Q k e) (de : Q d e) (ez : Contact.A Q e z) (ea : Contact.A Q e a)
    (xz : Contact.Agree Q k x z) (yz : Contact.Agree Q d y z) :
    Contact.Agree Q k x a ↔ Contact.Agree Q d y a := by
  constructor
  · intro h
    have row := echo_separate sym p (sym _ _ ke) ez ea
      (fun t kt => (xz t kt).symm.trans (h t kt))
    exact fun t dt => (yz t dt).trans (row t)
  intro h
  have row := echo_separate sym p (sym _ _ de) ez ea
    (fun t dt => (yz t dt).symm.trans (h t dt))
  exact fun t kt => (xz t kt).trans (row t)


/-- A paired comparison transports agreement while leaving its
    direction unchanged. -/
theorem diag_pair (sym : ∀ x y, Q x y → Q y x) (pair : sc_pair Q H G)
    (ix : H i x) (jb : H j b) :
    Contact.Agree Q k x b ↔ Contact.Agree Q k i j :=
  ⟨fun h => (frame_directional sym).mpr
    (hs_pair_same sym pair ix jb ((frame_directional sym).mp h)),
   fun h => (frame_directional sym).mpr
    (hs_pair_same sym (rb_shift_back pair) ix jb ((frame_directional sym).mp h))⟩


/-- Two tests through e can be compared on arbitrary inputs by checking
    steps from the second axis. The inputs have the same first reading.
    Their second readings b and c must agree after projection to the
    first axis along k and d respectively. -/
theorem diag_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (axis : ∀ k x a u v, Q k e → Contact.A Q f x → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (ke : Q k e) (de : Q d e) (fb : Contact.A Q f b) (fc : Contact.A Q f c)
    (ez : Contact.A Q e z) (ea : Contact.A Q e a) (xy : Contact.Agree Q e x y)
    (xb : Contact.Agree Q f x b) (yc : Contact.Agree Q f y c)
    (bz : Contact.Agree Q k b z) (cz : Contact.Agree Q d c z) :
    Contact.Agree Q k x a ↔ Contact.Agree Q d y a := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  rcases probe e x with ⟨t,et,xt⟩|miss
  · obtain ⟨_,_,q,move⟩ := echo_move sym p ee et (sym _ _ xt)
    have pair := sc_swap sym q
    obtain ⟨i,ix⟩ := pair.1.2.1 x
    obtain ⟨j,jy⟩ := pair.1.2.1 y
    obtain ⟨l,lb⟩ := pair.1.2.1 b
    obtain ⟨m,mc⟩ := pair.1.2.1 c
    obtain ⟨n,nz⟩ := pair.1.2.1 z
    obtain ⟨s,sa⟩ := pair.1.2.1 a
    have en := frame_direction.mpr ((pair.1.2.2 nz e).mpr (frame_direction.mp ez))
    have es := frame_direction.mpr ((pair.1.2.2 sa e).mpr (frame_direction.mp ea))
    have fl := frame_direction.mpr ((pair.1.2.2 lb f).mpr (frame_direction.mp fb))
    have fm := frame_direction.mpr ((pair.1.2.2 mc f).mpr (frame_direction.mp fc))
    obtain ⟨u,nu⟩ := total n
    have eu := diag_axis r ee fe both en nu
    obtain ⟨w,we,wf,step⟩ := nu
    have li := diag_unit r zero ee fe we wf fl ((pair.2.2 ix move).mpr xt)
      ((diag_pair sym pair ix lb).mp xb)
    have mj := diag_unit r zero ee fe we wf fm ((pair.2.2 jy move).mpr ((xy t et).mp xt))
      ((diag_pair sym pair jy mc).mp yc)
    have iu := axis k l n i u ke fl en ((diag_pair sym pair lb nz).mp bz) li
      ⟨w,we,wf,step⟩
    have ju := axis d m n j u de fm en ((diag_pair sym pair mc nz).mp cz) mj
      ⟨w,we,wf,step⟩
    exact (diag_pair sym pair ix sa).trans
      ((diag_common sym p ke de eu es iu ju).trans (diag_pair sym pair jy sa).symm)
  have xr := both x b (fun t et => ⟨fun h => (miss t et h).elim,
    fun h => (echo_quiet sym p ee fe et fb (sym _ _ h)).elim⟩) xb
  have yr := both y c (fun t et => ⟨fun h => (miss t et ((xy t et).mpr h)).elim,
    fun h => (echo_quiet sym p ee fe et fc (sym _ _ h)).elim⟩) yc
  exact diag_common sym p ke de ez ea
    (fun t kt => (xr t).trans (bz t kt)) (fun t dt => (yr t).trans (cz t dt))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagAgreement
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- On the diagonal d use every input. At any other test through
    the unit, only inputs on the second axis are needed. -/
theorem diag_agreement (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have total := echo_step r zero ee ff fe probe join
  have axis := fun k x a u v (ke : Q k e) (fx : Contact.A Q f x) =>
    test k x a u v ke (.inr fx)
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  intro k x a u v ke ea same xu av
  obtain ⟨b,fb,xb⟩ := echo_self sym p zero ff (probe f x)
  obtain ⟨z,ez,bz⟩ := echo_project sym p zero ke (probe k b)
  obtain ⟨c,fc,zc⟩ := echo_project sym p zero df (probe d z)
  have cz : Contact.Agree Q d c z := fun t dt => (zc t dt).symm
  have cross : ∃ y, Contact.Agree Q e x y ∧ Contact.Agree Q f c y :=
    echo_cross sym p zero ee ff fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) x c (fun h => h)
  obtain ⟨y,xy,cy⟩ := cross
  have yc : Contact.Agree Q f y c := fun t ft => (cy t ft).symm
  have ya := (diag_transfer r zero ee fe probe both total axis ke de fb fc ez ea
    xy xb yc bz cz).mp same
  obtain ⟨w,yw⟩ := total y
  have wv := test d y a w v de (.inl rfl) ea ya yw av
  have uw := (echo_agree r one xu yw).1 xy
  have ub : Contact.Agree Q f u b := fun t ft =>
    (xu.elim fun _ h => (h.2.2.1 t ft).symm.trans (xb t ft))
  have wc : Contact.Agree Q f w c := fun t ft =>
    (yw.elim fun _ h => (h.2.2.1 t ft).symm.trans (yc t ft))
  exact (diag_transfer r zero ee fe probe both total axis ke de fb fc ez
    (diag_axis r ee fe both ea av) uw ub wc bz cz).mpr wv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagReverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single incidence at the common test supplies the missing
    predecessor. This uses no perpendicular motion. -/
theorem diag_predecessor (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∃ n, Contact.A Q e n ∧ LocalStep Q e f n o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨b,fb,cb⟩ := echo_self sym p zero ff (probe f c)
  obtain ⟨n,en,bn⟩ := echo_project sym p zero de (probe d b)
  have eo : Contact.A Q e o := .inr (fun ⟨i,_,oi⟩ => zero i oi)
  exact ⟨n,en,d,de,df,fun t ft => ⟨fun h => (echo_quiet sym p ee fe en ft h).elim,
    fun h => (zero t h).elim⟩,n,b,c,o,en,fun _ _ => Iff.rfl,fb,
    fun t dt => (bn t dt).symm,ce,fun t ft => (cb t ft).symm,eo,
    fun t dt => ⟨fun h => (zero t h).elim,fun h => (dc t dt h).elim⟩,fun _ _ => Iff.rfl⟩


/-- Reflection of every comparison follows from the restricted
    forward tests and one silent entry on the common direction. -/
theorem diag_reflect (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have total := echo_step r zero ee ff fe probe join
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have send := diag_agreement r zero ee ff fe probe join both de df test
  have m := cancel_forward sym total (fun k x a u v ke fa =>
    send k x a u v ke ((cancel_axis sym ee run total both h).mp fa))
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  obtain ⟨N,g,_,left⟩ := cancel_left sym ee run zero m h both en no
  have rows := cancel_alias total g.1 left
  have vis (x : X) : sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
    rcases probe f x with ⟨t,ft,xt⟩|miss
    · obtain ⟨_,_,q,move⟩ := echo_move sym p ff ft (sym _ _ xt)
      obtain ⟨i,ix⟩ := q.2.1.2.1 x
      exact .inr ⟨_,_,i,rb_shift_back (sc_swap sym q),ix,((sc_swap sym q).2.2 ix move).mpr xt⟩
    exact .inl ((spin_quiet sym).mpr miss)
  have proxy := step_proxy sym ee run zero rows h vis ff m
  have direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := step_reflect sym ee run rows h m proxy
  refine lift_equality.mpr ⟨total,?_⟩
  intro k x y u v xu yv
  have eq := step_all (k:=k) sym ee run rows ff h vis m direct xu yv
  exact (frame_directional sym).trans (eq.trans (frame_directional sym).symm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagCorner
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- At the contact column of e, agreement at d alone separates.
    Pull both inputs back to the second axis. -/
theorem diag_column (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (we : Q w e) (same : Contact.Agree Q d c w) : Contact.Row Q c w := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨a,fa,ca⟩ := echo_self sym p zero ff (probe f c)
  obtain ⟨b,fb,wb⟩ := echo_self sym p zero ff (probe f w)
  have ac := diag_unit r zero ee fe de df fa ce ca
  have bw := diag_unit r zero ee fe de df fb we wb
  have ab := echo_separate sym p (sym _ _ df) fa fb
    (((lift_equality.mp eq).2 d a b c w ac bw).mpr same)
  exact lift_two_axes eq c w ((frame_directional sym).mpr (rb_shift_meet sym ce we))
    (fun i fi => (ca i fi).trans ((ab i).trans (wb i fi).symm))


/-- At every paired image of the diagonal, its perpendicular answer
    pulls back to the same row. No commutation has yet been used. -/
theorem diag_pull (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (dc : PathTurn Q f e d c) (pair : sc_pair Q G H) (dx : G d x)
    (xv : PathTurn Q f e x v) (vw : H v w) : Contact.Row Q c w := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have ce := ((incidence_match sym ee (normalize_axis sym p ee)).mpr (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q))
    c f rfl rfl).mpr (sym _ _ df)
  obtain ⟨b,fb⟩ := pair.2.1.1 f
  have we := ((incidence_match sym ee (normalize_axis sym p ee)).mpr
    (xv.2 f e ff ee fe) _ _ (repeat_paired.mpr (sc_swap sym pair)) w b vw fb).mpr
    (sym _ _ ((pair.2.2 dx fb).mp df))
  have dw := (spin_quiet sym).mp
    (spin_silent sym (rb_shift_back pair) dx vw ((spin_quiet sym).mpr xv.1))
  exact diag_column r zero ee ff fe probe eq de df ce we (fun t dt =>
    ⟨fun h => (dc.1 t dt h).elim,fun h => (dw t dt h).elim⟩)


/-- Agreement on one positive cell forces two paired changes
    to agree everywhere on rows. -/
theorem diag_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (left : sc_pair Q H G) (right : sc_pair Q A B)
    (xi : H x i) (xj : A x j) (it : Q i t) (jt : Q j t)
    (ya : H y a) (yb : A y b) : Contact.Row Q a b :=
  echo_pin sym p (repeat_paired.mpr (sc_join (rb_shift_back left) right))
    ⟨x,xi,xj⟩ ⟨y,ya,yb⟩ it jt

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagProducts
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Reading a path with the reference sent to a and then testing b
    gives the same row as exchanging a and b. This point comparison
    is equivalent to the full order law for paired changes. -/
theorem diag_products (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) : hs_pair_order Q ↔
    ∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  constructor
  · intro comm a b u v ea eb bu av
    obtain ⟨_,g⟩ := incidence_extend sym ee axis ea
    obtain ⟨_,h⟩ := incidence_extend sym ee axis eb
    exact comm (repeat_paired.mp (incidence_return.mp h)) (repeat_paired.mp (incidence_return.mp g))
      eb bu ea av
  intro cycle H G A B x i j l m pair other xi ij xl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,au⟩ := other.1.1 a
  obtain ⟨v,bv⟩ := pair.1.1 b
  have cover := echo_cover sym norm ee
  have vu := cycle a b v u (incidence_lift (repeat_paired.mpr pair) ea ea (cover e))
    (incidence_lift (repeat_paired.mpr other) eb eb (cover e))
    (incidence_lift (repeat_paired.mpr pair) ea bv (cover b))
    (incidence_lift (repeat_paired.mpr other) eb au (cover a))
  obtain ⟨t,et⟩ := (sc_join pair other).2.1.1 e
  have ut := ((sc_join pair other).2.2 ⟨a,ea,au⟩ et).mp ee
  exact diag_pin sym norm (sc_join pair other) (sc_join other pair)
    ⟨a,ea,au⟩ ⟨b,eb,bv⟩ ut ((vu t).mpr ut) ⟨i,xi,ij⟩ ⟨l,xl,lm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single column suffices. Only the entries in the direction
    of a known contact are compared, and only positive tests are
    used. There is no unit, slide, or second mark. -/
theorem exact_column (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (pair : sc_pair Q H G) (other : sc_pair Q A B)
    (kt : Q k t)
    (keep : ∀ x u, Contact.A Q k x → H x u → Contact.Match Q x t u s)
    (xi : H x i) (ij : A i j) (xl : A x l) (lm : H l m) :
    Contact.Row Q j m := by
  obtain ⟨y,yk⟩ := other.1.2.1 k
  obtain ⟨u,yu⟩ := pair.1.1 y
  obtain ⟨w,uw⟩ := other.1.1 u
  obtain ⟨v,kv⟩ := pair.1.1 k
  have ky := frame_direction.mpr ((other.1.2.2 yk k).mpr am_unit)
  have ws := (keep y u ky yu A B (repeat_paired.mpr other) k w yk uw).mp kt
  have vs := (keep k v (.inl am_refl) kv Eq Eq (repeat_paired.mpr (sc_refl Q)) k v rfl rfl).mp kt
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,yu,uw⟩ ⟨k,yk,kv⟩ ws vs ⟨i,xi,ij⟩ ⟨l,xl,lm⟩


/-- Convert the point tests to the column needed above. -/
theorem exact_commute (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (aj : Q a j) (change : ExactChange Q a v) (other : sc_pair Q A B)
    (xi : ContactPath Q a v x i) (iu : A i u) (xl : A x l) (lm : ContactPath Q a v l m) :
    Contact.Row Q u m := by
  obtain ⟨s,_,read⟩ := change.2 j
  have pair := echo_pair sym p aj (exact_shared change)
  refine exact_column sym p (repeat_paired.mp pair) other aj (s:=s) ?_ xi iu xl lm
  intro b c _ bc H G test h g bh cg
  obtain ⟨z,az⟩ := test.1.1 a
  have id := exact_identity change
  exact read b c bc z h g (incidence_lift test az az (id a))
    (incidence_lift test az bh (id b)) (incidence_lift test az cg (id c))


/-- Every live first input of the direction reaches the representative
    in two steps of the very same exact comparison. -/
theorem exact_twice (sym : ∀ x y, Q x y → Q y x)
    (h : ReturnedCell Q k x v) (vs : Q v s) (ky : Contact.A Q k y) (yt : Q y t) :
    ∃ a j, Q a j ∧ ExactChange Q a v ∧ ContactPath Q a v y a ∧ ContactPath Q a v a v := by
  obtain ⟨a,av,ya,change⟩ := (h.2.2.resolve_left (fun z => z s vs)) y t ky yt
  have step := normalize_second sym (exact_shared change) ya av yt
  rcases ya.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
  · exact (z t yt).elim
  exact ⟨a,j,aj,change,ya,step⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactOrder
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The output is on the reading direction. Membership was not
    requested of the representative. -/
theorem exact_axis (sym : ∀ x y, Q x y → Q y x)
    (kt : Q k t) (h : ReturnedCell Q k x v) : Contact.A Q k v := by
  rcases h.2.2 with blank|run
  · exact .inr (fun ⟨i,_,vi⟩ => blank i vi)
  obtain ⟨a,av,ka,change⟩ := run k t (.inl am_refl) kt
  have step := normalize_second sym (exact_shared change) ka av kt
  exact (step.1 k).mp ((ka.1 k).mp (.inl am_refl))


/-- At any one returned contact a given paired change agrees
    everywhere with the square of an exact change. Move the second
    comparison through each factor. -/
theorem exact_square (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) (h : ReturnedCell Q k t v)
    (pair : sc_pair Q H G) (other : sc_pair Q A B)
    (xi : H x i) (ij : A i j) (xl : A x l) (lm : H l m) :
    Contact.Row Q j m := by
  have vk := h.2.1.mp kt
  obtain ⟨y,yv⟩ := pair.1.2.1 v
  obtain ⟨s,sk⟩ := pair.2.1.2.1 k
  have ky := frame_direction.mpr ((pair.1.2.2 yv k).mpr (frame_direction.mp (exact_axis sym kt h)))
  obtain ⟨a,b,ab,g,ya,av⟩ := exact_twice sym h vk ky ((pair.2.2 yv sk).mpr vk)
  have q := repeat_paired.mp (echo_pair sym p ab (exact_shared g))
  have sq {z r c d : X} (zr : H z r) (zc : ContactPath Q a v z c) (cd : ContactPath Q a v c d) :=
    diag_pin sym p pair (sc_join q q) yv ⟨a,ya,av⟩ vk vk zr ⟨c,zc,cd⟩
  obtain ⟨c,xc⟩ := g.1 x
  obtain ⟨d,cd⟩ := g.1 c
  obtain ⟨u,du⟩ := other.1.1 d
  obtain ⟨w,cw⟩ := other.1.1 c
  obtain ⟨n,ln⟩ := g.1 l
  obtain ⟨z,nz⟩ := g.1 n
  obtain ⟨r,wr⟩ := g.1 w
  have ju := rw_pair_congr other ij du (sq xi xc cd)
  have ur := exact_commute sym p ab g other cd du cw wr
  have wn := exact_commute sym p ab g other xc cw xl ln
  exact am_trans ju (am_trans ur (am_trans (rw_pair_congr q wr nz wn) (am_rev (sq lm ln nz))))


/-- No contact is specified in advance. A positive test on either
    side supplies the contact used to prove its own return. -/
theorem exact_order (r : ∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) : hs_pair_order Q := by
  obtain ⟨sym,p⟩ := echo_contact.mpr (exact_echo r)
  intro H G A B x i j l m pair other xi ij xl lm
  have go (k t : X) (kt : Q k t) : Contact.Row Q j m := by
    obtain ⟨v,h⟩ := r k t kt
    exact exact_square sym p kt h pair other xi ij xl lm
  exact fun t => ⟨fun jt => (go j t jt t).mp jt,fun mt => (go m t mt t).mpr mt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The exchange law upgrades the return of shared contacts to
    equality of all comparisons on every column. -/
theorem exact_upgrade (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (comm : hs_pair_order Q) (aj : Q a j) (shared : KeepsShared Q a v) :
    ExactChange Q a v := by
  have q := repeat_paired.mp (echo_pair sym p aj shared)
  have cover := echo_cover sym p aj
  have extend (b : X) (ab : ContactPath Q a b a b) : ∃ c, PathReturn Q a b c := by
    have hit : ∃ i, Q b i := by
      rcases ab.2 with ⟨z,_⟩|⟨_,_,⟨_,_,s,_,_,_,bs,_⟩,_⟩
      · exact (z j aj).elim
      exact ⟨s,bs⟩
    obtain ⟨i,bi⟩ := hit
    obtain ⟨_,_,pair,h⟩ := echo_move sym p aj ((ab.1 a).mp (.inl am_refl)) bi
    obtain ⟨c,ac⟩ := pair.2.1.1 a
    exact ⟨c,incidence_return.mpr (incidence_pair sym cover (repeat_paired.mpr pair) h ac)⟩
  refine ⟨shared.1,?_⟩
  intro t
  obtain ⟨s,ts⟩ := q.2.1.1 t
  refine ⟨s,fun k => ((repeat_paired.mpr q).2.1.2.2 ts k).mp,?_⟩
  intro x u xu
  apply (incidence_compare cover extend).mp
  intro H G test i l xi ul
  obtain ⟨m,im⟩ := shared.1 i
  have lm := comm q (repeat_paired.mp test) xu ul xi im
  exact (q.2.2 im ts).trans (lm s).symm


/-- Every representative on a live direction is reachable, even
    for a cell whose value is not a contact. -/
theorem exact_restore (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (comm : hs_pair_order Q) (kt : Q k t)
    (kv : Contact.A Q k v) (read : Contact.Agree Q k x v) : ReturnedCell Q k x v := by
  have hit : Q k x ↔ Q v k := (Iff.intro (sym k x) (sym x k)).trans (read k (.inl am_refl))
  refine ⟨read,hit,?_⟩
  rcases echo_cases sym p kt v with blank|⟨s,vs⟩
  · exact .inl blank
  right
  intro y i ky yi
  obtain ⟨a,shared,ya,av⟩ := echo_path sym p vs ((echo_line sym p kt kv vs y).mp ky) yi
  have live : ∃ j, Q a j := by
    rcases ya.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
    · exact (z i yi).elim
    exact ⟨j,aj⟩
  obtain ⟨j,aj⟩ := live
  exact ⟨a,(av.1 a).mp (.inl am_refl),ya,exact_upgrade sym p comm aj shared⟩


/-- Exact return of positive entries alone is precisely the old
    contact equation together with exchange, including empty tables. -/
theorem exact_positive :
    (∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q := by
  refine ⟨fun r => ⟨exact_echo r,exact_order r⟩,?_⟩
  rintro ⟨r,comm⟩ k x kx
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨v,_,kv,read,_⟩ := echo_row sym p kx
  exact ⟨v,exact_restore sym p comm kx kv ((read x).mp kx)⟩


/-- A live row suffices to extract projection also at blank
    references. A blank sees every point in its direction. -/
theorem exact_cells (ij : Q i j) :
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) := by
  constructor
  · intro h
    obtain ⟨r,comm⟩ := exact_positive.mp (fun k x kx => h k x x kx)
    obtain ⟨sym,p⟩ := echo_contact.mpr r
    refine ⟨r,comm,?_⟩
    intro k x
    rcases echo_cases sym p ij k with z|⟨t,kt⟩
    · exact ⟨x,.inr (fun ⟨t,kt,_⟩ => z t kt),fun _ _ => Iff.rfl⟩
    obtain ⟨v,back⟩ := h k t x kt
    exact ⟨v,exact_axis sym kt back,back.1⟩
  rintro ⟨r,comm,project⟩ k t x kt
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨v,kv,read⟩ := project k x
  exact ⟨v,exact_restore sym p comm kt kv read⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactAgreement
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two independent readings separate rows as soon as every pair
    of distinct rows has just one direction of agreement. -/
theorem exact_two (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (et : Q e t) (off : ¬ Contact.A Q e f)
    (ex : Contact.Agree Q e x y) (fy : Contact.Agree Q f x y) : Contact.Row Q x y := by
  obtain ⟨k,u,ku,_,only⟩ := equalize x y
  rcases only e ex with row|ke
  · exact row
  exact (only f fy).resolve_right (fun kf => off ((echo_line sym p ku ke et f).mp kf))


/-- A missing contact gives two distinct representatives on one
    direction. Their common reading must be blank. -/
theorem exact_blank (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ij : Q i j) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (miss : ¬ Q x y) : ∃ o, Origin Q o := by
  rcases echo_cases sym p ij x with z|⟨t,xt⟩
  · exact ⟨x,z⟩
  obtain ⟨v,xv,dirs,_⟩ := normalize_target sym p xt
  obtain ⟨a,xa,ya⟩ := project x y
  have va := local_incidence ((dirs a).mp (local_incidence xa))
  have diff (row : Contact.Row Q v a) := miss (sym _ _ ((ya x (.inl am_refl)).mpr
    ((row x).mp (sym _ _ xv))))
  obtain ⟨k,s,ks,same,_⟩ := equalize v a
  obtain ⟨o,ko,vo⟩ := project k v
  refine ⟨o,?_⟩
  intro b ob
  obtain ⟨l,ol,dir,_⟩ := normalize_target sym p ob
  have kl := (dir k).mp ko
  have vl := (vo l kl).mpr ol
  exact diff (ge_touch (frame_direction.mp va) vl ((same l kl).mp vl))


/-- Compare a live row with the blank. The equalizing direction
    is precisely its perpendicular, and conversely. -/
theorem exact_perp (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (et : Q e t) :
    ∃ f s, Q f s ∧ ∀ x, Contact.A Q f x ↔ ∀ b, Contact.A Q e b → ¬ Q x b := by
  obtain ⟨f,s,fs,same,only⟩ := equalize e o
  have fe (x : X) (fx : Contact.A Q f x) (ex : Q e x) := zero x ((same x fx).mp ex)
  refine ⟨f,s,fs,fun x => ⟨fun fx b eb xb => echo_quiet sym p et fe eb fx (sym _ _ xb),?_⟩⟩
  intro quiet
  rcases echo_cases sym p et x with z|⟨r,xr⟩
  · exact .inr (fun ⟨l,_,xl⟩ => z l xl)
  have xo : Contact.Agree Q x e o := by
    intro l xl
    exact ⟨fun el => (echo_quiet sym p xr quiet xl (.inl am_refl) (sym _ _ el)).elim,fun ol => (zero l ol).elim⟩
  exact (only x xo).resolve_left (fun row => zero t ((row t).mp et))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactIncidence
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every live direction has a reciprocal perpendicular. Its
    representative need not be a unit. -/
theorem exact_polar (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (et : Q e t) :
    ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨f,s,fs,left⟩ := exact_perp sym p equalize zero et
  obtain ⟨g,u,gu,right⟩ := exact_perp sym p equalize zero fs
  have ge := (right e).mpr (fun i fi ei => (left i).mp fi e (.inl am_refl) (sym _ _ ei))
  exact ⟨f,s,fs,fun x => ⟨(echo_line sym p gu ge et x).symm.trans (right x),left x⟩⟩


/-- Either the common reading has a contact, or both inputs are
    on the perpendicular. The latter is excluded off a direction. -/
theorem exact_join (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (a b : X) (off : ¬ Contact.A Q a b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨k,s,ks,same,_⟩ := equalize a b
  obtain ⟨v,kv,av⟩ := project k a
  rcases echo_cases sym p ks v with z|⟨l,vl⟩
  · obtain ⟨f,t,ft,line⟩ := exact_perp sym p equalize zero ks
    have fa := (line a).mpr (fun i ki ai => z i ((av i ki).mp ai))
    have fb := (line b).mpr (fun i ki bi => z i ((av i ki).mp ((same i ki).mpr bi)))
    rcases echo_cases sym p ks a with blank|⟨u,au⟩
    · exact (off (.inr (fun ⟨i,ai,_⟩ => blank i ai))).elim
    exact (off ((echo_line sym p ft fa au b).mp fb)).elim
  obtain ⟨t,vt,dir,_⟩ := normalize_target sym p vl
  have kt := (dir k).mp kv
  have at' := (av t kt).mpr vt
  exact ⟨t,at',(same t kt).mp at'⟩


/-- Two distinct rows sharing a contact cannot both contact
    themselves. Otherwise the rows agree in both directions. -/
theorem exact_exception (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (ee : Q e e) (de : Q d e) (df : Q d f) (miss : ¬ Q e f) : ¬ Q d d := by
  intro dd
  have off (ed : Contact.A Q e d) := miss ((ge_touch (frame_direction.mp ed) ee de f).mpr df)
  have row := exact_two sym p equalize ee off
    ((frame_directional sym).mpr (rb_shift_meet sym ee de))
    ((frame_directional sym).mpr (rb_shift_meet sym (sym _ _ de) dd))
  exact miss ((row f).mpr df)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactGeometry
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Before choosing any unit or using a reading composition law,
    the two unmarked consistency checks on a nonconstant relation
    supply the perpendicular and incidence results at every live row. -/
theorem exact_geometry (ij : Q i j) (h : (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧ (∃ o, Origin Q o) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ e t, Q e t → ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    (∀ e t f, Q e t → ¬ Contact.A Q e f →
      ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    (∀ e d f, Q e e → Q d e → Q d f → ¬ Q e f → ¬ Q d d) := by
  obtain ⟨⟨x,y,miss⟩,read,equalize⟩ := h
  obtain ⟨r,comm,project⟩ := (exact_cells ij).mp read
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨o,zero⟩ := exact_blank sym p ij project equalize miss
  exact ⟨r,comm,⟨o,zero⟩,project,exact_join sym p equalize zero project,
    fun _ _ et => exact_polar sym p equalize zero et,
    fun _ _ _ et off _ _ ex fy => exact_two sym p equalize et off ex fy,
    fun _ _ _ => exact_exception sym p equalize⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Read an intersection at k. The first reading is a. The
    second is represented on f by t, which reads b at k.
    All three reported values lie on the first direction. -/
def CrossReading (Q : X → X → Prop) (e f k a b c : X) :=
  Contact.A Q e a ∧ Contact.A Q e b ∧ Contact.A Q e c ∧
  ∃ t x, Contact.A Q f t ∧ Contact.Agree Q k t b ∧ Contact.Agree Q e x a ∧
    Contact.Agree Q f x t ∧ Contact.Agree Q k x c


/-- At d the geometry computes a value at every pair of arguments.
    No algebraic operations or motion tests are needed. -/
theorem diag_total (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) : ∃ c, CrossReading Q e f d a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,bt⟩ := echo_project sym norm zero df (probe d b)
  have cross : ∃ x, Contact.Agree Q e a x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee ff fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) a t (fun h => h)
  obtain ⟨x,ax,tx⟩ := cross
  obtain ⟨c,ec,xc⟩ := echo_project sym norm zero de (probe d x)
  exact ⟨c,ea,eb,ec,t,x,ft,fun i di => (bt i di).symm,fun i ei => (ax i ei).symm,
    fun i fi => (tx i fi).symm,xc⟩


/-- An intersection with the prescribed readings has the
    same diagonal reading as the original intersection. -/
theorem diag_value (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (df : Q d f)
    (h : CrossReading Q e f d a b c) (xa : Contact.Agree Q e x a)
    (xt : Contact.Agree Q f x t) (ft : Contact.A Q f t) (tb : Contact.Agree Q d t b) :
    Contact.Agree Q d x c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,s,y,fs,sb,ya,ys,yc⟩ := h
  have ts := echo_separate sym norm (sym _ _ df) ft fs (fun i di => (tb i di).trans (sb i di).symm)
  have xy := both x y (fun i ei => (xa i ei).trans (ya i ei).symm)
    (fun i fi => (xt i fi).trans ((ts i).trans (ys i fi).symm))
  exact fun i di => (xy i).trans (yc i di)


theorem diag_unique (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (h : CrossReading Q e f d a b c) (g : CrossReading Q e f d a b z) : Contact.Row Q c z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,ez,t,x,ft,tb,xa,xt,xz⟩ := g
  have xc := diag_value r both df h xa xt ft tb
  exact echo_separate sym norm (sym _ _ de) h.2.2.1 ez (fun i di => (xc i di).symm.trans (xz i di))


/-- The special first input e gives precisely the original step
    on the first direction, even when representatives repeat. -/
theorem diag_one (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    CrossReading Q e f d e a b ↔ LocalStep Q e f a b := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  constructor
  · rintro ⟨_,_,_,t,x,ft,ta,xe,xt,xb⟩
    exact ⟨d,de,df,fun i fi => ⟨fun h => (echo_quiet sym norm ee fe ea fi h).elim,
      fun h => (echo_quiet sym norm ee fe eb fi h).elim⟩,a,t,x,b,ea,fun _ _ => Iff.rfl,ft,
      fun i di => (ta i di).symm,(xe e (.inl (fun _ => Iff.rfl))).mpr ee,
      fun i fi => (xt i fi).symm,eb,fun i di => (xb i di).symm,fun _ _ => Iff.rfl⟩
  rintro ⟨k,ke,kf,anchor⟩
  obtain ⟨_,i,t,x,j,ei,ai,ft,it,xe,tx,ej,jx,bj⟩ :=
    local_rename (local_corner sym both ke kf de df) anchor
  have ia := echo_separate sym norm ee ea ei ai
  have jb := echo_separate sym norm ee eb ej bj
  exact ⟨.inl (fun _ => Iff.rfl),ea,eb,t,x,ft,fun u du => ((ia u).trans (it u du)).symm,
    (frame_directional sym).mpr (rb_shift_meet sym xe ee),fun u fu => (tx u fu).symm,
    fun u du => ((jb u).trans (jx u du)).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerTransport
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A paired change acts on the three values at once, keeping the
    direction of the reading fixed. -/
theorem corner_pair (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q H G) (ai : H a i) (bj : H b j) (cu : H c u)
    (h : CrossReading Q e f k a b c) : CrossReading Q e f k i j u := by
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  obtain ⟨s,ts⟩ := pair.1.1 t
  obtain ⟨y,xy⟩ := pair.1.1 x
  have move {v w l} (vw : H v w) (lv : Contact.A Q l v) : Contact.A Q l w :=
    frame_direction.mpr ((pair.1.2.2 vw l).mp (frame_direction.mp lv))
  exact ⟨move ai ea,move bj eb,move cu ec,s,y,move ts ft,
    (diag_pair sym pair ts bj).mpr tb,(diag_pair sym pair xy ai).mpr xa,
    (diag_pair sym pair xy ts).mpr xt,(diag_pair sym pair xy cu).mpr xc⟩


theorem corner_name (h : CrossReading Q e f k a b c)
    (ai : Contact.Row Q a i) (bj : Contact.Row Q b j) (cu : Contact.Row Q c u) :
    CrossReading Q e f k i j u := by
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨frame_direction.mpr (am_along (frame_direction.mp ea) ai),
    frame_direction.mpr (am_along (frame_direction.mp eb) bj),
    frame_direction.mpr (am_along (frame_direction.mp ec) cu),t,x,ft,
    fun l kl => (tb l kl).trans (bj l),fun l el => (xa l el).trans (ai l),xt,
    fun l kl => (xc l kl).trans (cu l)⟩


/-- Association at the unit extends to each live first argument. -/
theorem corner_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (xs : Q x s) (ab : CrossReading Q e f d a b c) (xa : CrossReading Q e f d x a u)
    (xc : CrossReading Q e f d x c v) : CrossReading Q e f d u b v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee xa.1 xs
  obtain ⟨i,ia⟩ := pair.1.2.1 a
  obtain ⟨j,jb⟩ := pair.1.2.1 b
  obtain ⟨l,lc⟩ := pair.1.2.1 c
  obtain ⟨m,mu⟩ := pair.1.2.1 u
  obtain ⟨n,nv⟩ := pair.1.2.1 v
  have back := rb_shift_back pair
  exact corner_pair sym pair mu jb nv (assoc i j l m n
    (corner_pair sym back ia jb lc ab) (corner_pair sym back ex ia mu xa)
    (corner_pair sym back ex lc nv xc))


/-- A live first-axis value can be read by a positive test in
    every direction meeting the unit. -/
theorem corner_hit (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q) (ke : Q k e)
    (ea : Contact.A Q e a) (as' : Q a s) : ∃ t, Contact.A Q k t ∧ Q a t := by
  obtain ⟨_,_,pair,h⟩ := echo_move sym norm (sym _ _ ke) ea as'
  obtain ⟨t,kt⟩ := pair.2.1.1 k
  exact ⟨t,frame_direction.mpr ((pair.2.1.2.2 kt k).mp am_unit),
    (pair.2.2 h kt).mp (sym _ _ ke)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerProject
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A reading represented within its own direction answers the
    contact search. Orthogonal readings supply a blank row. -/
theorem corner_search (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) :
    (∃ o, Origin Q o) ∧
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
  constructor
  · obtain ⟨o,fo,eo⟩ := project f e
    refine ⟨o,?_⟩
    intro t ot
    obtain ⟨v,ov,dir,_⟩ := normalize_target sym norm ot
    have fv := (dir f).mp fo
    exact fe v fv ((eo v fv).mpr ov)
  intro k x
  obtain ⟨a,ka,xa⟩ := project k x
  rcases echo_cases sym norm ee a with z|⟨s,as'⟩
  · exact .inr (fun t kt h => z t ((xa t kt).mp h))
  obtain ⟨t,at',dir,_⟩ := normalize_target sym norm as'
  have kt := (dir k).mp ka
  exact .inl ⟨t,kt,(xa t kt).mpr at'⟩


theorem corner_project (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) (k x : X) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  rcases echo_cases sym norm ee k with empty|⟨i,ki⟩
  · have kx : Contact.A Q k x := .inr (fun h => Exists.elim h (fun t g => empty t g.1))
    exact ⟨x,kx,fun _ _ => Iff.rfl⟩
  exact echo_self sym norm zero ki (probe k x)


/-- Joint contact is a derived row and either representative
    gives precisely the same reading relation. -/
theorem corner_joint (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) :
    ∃ d, Q d e ∧ Q d f := by
  obtain ⟨d,ed,fd⟩ := join e f (echo_off sym norm ee fe
    (.inl (fun _ => Iff.rfl)) (.inl (fun _ => Iff.rfl)) ee ff)
  exact ⟨d,sym _ _ ed,sym _ _ fd⟩


theorem corner_change (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) (ke : Q k e) (kf : Q k f)
    (h : CrossReading Q e f d a b c) : CrossReading Q e f k a b c := by
  have dk := echo_line sym norm de (.inl (local_corner sym both ke kf de df)) ke
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨ea,eb,ec,t,x,ft,fun u ku => tb u ((dk u).mpr ku),xa,xt,
    fun u ku => xc u ((dk u).mpr ku)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceZero
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The two perpendicular directions can also be recovered from
    the older row-separation condition. A live second mark suffices. -/
theorem silence_perp (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) :
    ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ef (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    echo_quiet sym norm ee fe et (.inl am_refl) (sym _ _ ft)
  intro x
  exact ⟨⟨fun ex _ ft => echo_quiet sym norm ee fe ex ft,
    fun miss => echo_silent r zero fs ee ef probe (fun a b h g => both a b g h) miss⟩,
    ⟨fun fx _ et => echo_quiet sym norm fs ef fx et,
     fun miss => echo_silent r zero ee fs fe probe both miss⟩⟩


/-- The right blank leaves the first value unchanged, even if
    different points could have the same two marked readings. -/
theorem silence_zero (zero : Origin Q o)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (ea : Contact.A Q e a) : CrossReading Q e f d a o a := by
  have blank (k : X) : Contact.A Q k o :=
    .inr (fun h => Exists.elim h (fun t g => zero t g.2))
  exact ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun t ft => ⟨fun h => ((perp a).1.mp ea t ft h).elim,fun h => (zero t h).elim⟩,
    fun _ _ => Iff.rfl⟩


theorem silence_value (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (h : CrossReading Q e f d a o u) : Contact.Row Q a u := by
  obtain ⟨ea,_,eu,t,x,ft,to',xa,xt,xu⟩ := h
  have fo : Contact.A Q f o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  have row := echo_separate sym norm (sym _ _ df) ft fo to'
  have ex := (perp x).1.mpr (fun i fi hi => zero i ((row i).mp ((xt i fi).mp hi)))
  have ax := echo_separate sym norm ee ex ea xa
  have ux := echo_separate sym norm (sym _ _ de) ex eu xu
  exact fun i => (ax i).symm.trans (ux i)


/-- Associate at the blank. Two outputs u,v for the same e + a
    give a reading u + 0 = v, whence the outputs have equal rows. -/
theorem silence_unique (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (a u v : X) (h : CrossReading Q e f d e a u) (g : CrossReading Q e f d e a v) :
    Contact.Row Q u v :=
  silence_value sym norm zero ee perp de df
    (assoc a o a u v (silence_zero zero perp h.2.1) h g)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- At the first unit, equality of the second readings propagates
    to every direction meeting that unit. -/
theorem silence_column (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v)
    (xe : Q x e) (ye : Q y e) (xy : Contact.Agree Q f x y) (ke : Q k e) :
    Contact.Agree Q k x y := by
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero fs (probe f x)
  obtain ⟨a,ea,ta⟩ := echo_project sym norm zero ke (probe k t)
  obtain ⟨u,eu,xu⟩ := echo_project sym norm zero ke (probe k x)
  obtain ⟨v,ev,yv⟩ := echo_project sym norm zero ke (probe k y)
  have first : CrossReading Q e f k e a u :=
    ⟨.inl am_refl,ea,eu,t,x,ft,ta,(frame_directional sym).mpr (rb_shift_meet sym xe ee),xt,xu⟩
  have second : CrossReading Q e f k e a v :=
    ⟨.inl am_refl,ea,ev,t,y,ft,ta,(frame_directional sym).mpr (rb_shift_meet sym ye ee),
      fun i fi => (xy i fi).symm.trans (xt i fi),yv⟩
  have uv := unique a u v (unit k a u ke first) (unit k a v ke second)
  exact fun i ki => (xu i ki).trans ((uv i).trans (yv i ki).symm)


/-- Every test lies either in the second direction or in a
    direction with a representative contacting e. -/
theorem silence_cover (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) (x : X) :
    Contact.A Q f x ∨ ∃ k, Q k e ∧ Contact.A Q k x := by
  rcases probe e x with ⟨t,et,xt⟩|miss
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee et (sym _ _ xt)
    obtain ⟨k,kx⟩ := pair.2.1.2.1 x
    exact .inr ⟨k,sym _ _ ((pair.2.2 h kx).mpr (sym _ _ xt)),
      frame_direction.mpr (pair.2.1.aligned kx)⟩
  exact .inl ((orth x).mpr miss)


/-- A single contact with e reduces separation to one reading.
    This argument uses no displacement or turn. -/
theorem silence_unit (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v)
    (xe : Q x e) (ye : Q y e) (xy : Contact.Agree Q f x y) : Contact.Row Q x y := by
  intro t
  rcases silence_cover sym norm ee probe orth t with ft|⟨k,ke,kt⟩
  · exact xy t ft
  exact silence_column sym norm zero ee fs probe unit unique xe ye xy ke t kt

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceRows
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Normalize a positive first reading at the unit. When it is
    silent, both points lie in the second direction already. -/
theorem silence_separate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  intro x y first second
  rcases probe e x with ⟨t,et,xt⟩|silent
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee et (sym _ _ xt)
    obtain ⟨i,ix⟩ := pair.2.1.2.1 x
    obtain ⟨j,jy⟩ := pair.2.1.2.1 y
    have ie := sym _ _ ((pair.2.2 h ix).mpr (sym _ _ xt))
    have je := sym _ _ ((pair.2.2 h jy).mpr (sym _ _ ((first t et).mp xt)))
    have q := sc_swap sym pair
    exact rw_pair_congr q ix jy (silence_unit sym norm zero ee (sym _ _ df)
      probe orth unit unique ie je ((diag_pair sym q ix jy).mp second))
  have fx := (orth x).mpr silent
  have fy := (orth y).mpr (fun i ei yi => silent i ei ((first i ei).mpr yi))
  obtain ⟨u,fu,dir,_⟩ := normalize_target sym norm (sym _ _ df)
  exact echo_separate sym norm fu fx fy (fun i ui =>
    second i (local_incidence ((dir i).mpr (local_incidence ui))))


/-- The perpendicular mark is live. A blank reference would put
    the first unit on its own silent direction. -/
theorem silence_joint (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) :
    ∃ d, Q d e ∧ Q d f := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  rcases echo_cases sym norm ee f with blank|⟨s,fs⟩
  · exact (fe e (.inr (fun h => Exists.elim h (fun i g => blank i g.1))) ee).elim
  obtain ⟨d,ed,fd⟩ := join e f (echo_off sym norm ee fe (.inl am_refl) (.inl am_refl) ee fs)
  exact ⟨d,sym _ _ ed,sym _ _ fd⟩


/-- Mutual perpendicularity and the original two reading laws
    give full row separation. -/
theorem silence_rows (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  exact silence_separate r zero ee probe (fun x => (perp x).2) df unit
    (silence_unique sym norm zero ee perp de df assoc)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerSolve
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Independent directions can realize any two live readings.
    Only positive contacts are needed for the two prescribed values. -/
theorem corner_join (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (ks : Q k s) (dl : Q d l) (off : ¬ Contact.A Q k d)
    (i : ∃ t, Contact.A Q k t ∧ Q a t) (j : ∃ t, Contact.A Q d t ∧ Q z t) :
    ∃ x, Contact.Agree Q k x a ∧ Contact.Agree Q d x z := by
  obtain ⟨t,kt,at'⟩ := i
  obtain ⟨u,du,zu⟩ := j
  have tu : ¬ Contact.A Q t u := by
    intro h
    have ku := (echo_line sym norm ks kt (sym _ _ at') u).mpr h
    exact off (local_incidence ((echo_line sym norm dl du (sym _ _ zu) k).mpr
      (local_incidence ku)))
  obtain ⟨x,tx,ux⟩ := join t u tu
  exact ⟨x,echo_read sym norm ks kt (sym _ _ tx) at',echo_read sym norm dl du (sym _ _ ux) zu⟩


/-- Solve a ⊕ b = z for b whenever a and z are live.
    The missing input may be blank. -/
theorem corner_right (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (as' : Q a s) (ez : Contact.A Q e z) (zl : Q z l) :
    ∃ b, CrossReading Q e f d a b z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have off : ¬ Contact.A Q e d := fun h =>
    echo_quiet sym norm ee fe h (.inl (fun _ => Iff.rfl)) df
  obtain ⟨x,xa,xz⟩ := corner_join sym norm join ee de off
    (corner_hit sym norm ee ea as') (corner_hit sym norm de ez zl)
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero ff (probe f x)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  exact ⟨b,ea,eb,ez,t,x,ft,tb,xa,xt,xz⟩


/-- Solve a ⊕ e = z for a whenever z is live. -/
theorem corner_left (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ez : Contact.A Q e z) (zl : Q z l) : ∃ a, CrossReading Q e f d a e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have off : ¬ Contact.A Q f d := fun h => fe d h (sym _ _ de)
  have fdir : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  obtain ⟨x,xf,xz⟩ := corner_join sym norm join ff de off
    ⟨f,fdir,ff⟩ (corner_hit sym norm de ez zl)
  obtain ⟨a,ea,xa⟩ := echo_self sym norm zero ee (probe e x)
  exact ⟨a,ea,.inl (fun _ => Iff.rfl),ez,f,x,fdir,
    (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de)),xa,xf,xz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- At a blank first argument the unit in the second slot is unchanged. -/
theorem corner_zero (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (de : Q d e) (df : Q d f) :
    CrossReading Q e f d o e e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ff : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have same := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),u,u,f,f,ff,same,?_,fun _ _ => Iff.rfl,same⟩
  exact fun t et => ⟨fun h => (echo_quiet sym norm ee fe et ff (sym _ _ h)).elim,
    fun h => (zero t h).elim⟩


theorem corner_one (zero : Origin Q o)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b) :
    CrossReading Q e f d e o e := by
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have silent (k : X) : Contact.A Q k o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  exact ⟨u,silent e,u,o,e,silent f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun t ft => ⟨fun h => (fe t ft h).elim,fun h => (zero t h).elim⟩,fun _ _ => Iff.rfl⟩


/-- The joint contact is self-contacting exactly when the diagonal
    reading is idempotent at the first unit. -/
theorem corner_cell (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (ff : Q f f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) :
    Q d d ↔ CrossReading Q e f d e e e := by
  obtain ⟨sym,_⟩ := echo_contact.mpr r
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have v : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  have fe := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have first := (frame_directional sym).mpr (rb_shift_meet sym de ee)
  have second := (frame_directional sym).mpr (rb_shift_meet sym df ff)
  exact ⟨fun h => ⟨u,u,u,f,d,v,fe,first,second,
    (frame_directional sym).mpr (rb_shift_meet sym h (sym _ _ de))⟩,
    fun h => (diag_value r both df h first second v fe d (.inl (fun _ => Iff.rfl))).mpr
      (sym _ _ de)⟩


/-- A live value z absorbed on the right by e forces z ⊕ z = z.
    Transporting that equality to the unit forces diagonal self-contact. -/
theorem corner_absorb (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (zl : Q z l) (absorb : CrossReading Q e f d e z e) : Q d d := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ez := absorb.2.1
  obtain ⟨x,xe⟩ := corner_left r zero ee ff fe probe join de df ez zl
  have zz : CrossReading Q e f d z z z := by
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · have ze := diag_unique r both de df xe (corner_zero r empty ee fe de df)
      exact corner_name absorb (am_rev ze) am_refl (am_rev ze)
    exact corner_assoc r ee assoc xs absorb xe xe
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ee ez zl
  exact (corner_cell r ee ff both de df).mpr
    (corner_pair sym (rb_shift_back pair) move move move zz)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerSplit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A silent sum with first input e supplies the perpendicular
    incidence itself, by retaining the intersection which gave the sum. -/
theorem corner_silent (ee : Q e e) (blank : Origin Q z)
    (h : CrossReading Q e f d e a z) :
    ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t := by
  obtain ⟨_,_,_,_,c,_,_,ce,_,cz⟩ := h
  exact ⟨c,(ce e (.inl (fun _ => Iff.rfl))).mpr ee,fun t dt ct => blank t ((cz t dt).mp ct)⟩


/-- No decidability assumption on Q. Compute e ⊕ e, solve
    (e ⊕ e) ⊕ b = e, and inspect e ⊕ b. -/
theorem corner_split (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    Q d d ∨ ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have total {i} (ei : Contact.A Q e i) := diag_total r zero ee ff fe probe join de df u ei
  obtain ⟨a,dbl⟩ := total u
  rcases echo_cases sym norm ee a with empty|⟨s,as'⟩
  · exact .inr (corner_silent ee empty dbl)
  obtain ⟨b,ab⟩ := corner_right r zero ee ff fe probe join de df dbl.2.2.1 as' u ee
  obtain ⟨z,eb⟩ := total ab.2.1
  rcases echo_cases sym norm ee z with blank|⟨l,zl⟩
  · exact .inr (corner_silent ee blank eb)
  obtain ⟨v,ez⟩ := total eb.2.2.1
  have ve := diag_unique r both de df (assoc e b z a v eb dbl ez) ab
  exact .inl (corner_absorb r zero ee ff fe probe join both de df assoc zl
    (corner_name ez am_refl am_refl ve))


/-- The two outcomes are incompatible. This uses only association
    at e and the two projections of c. -/
theorem corner_exclusive (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ¬ Q d d := by
  intro dd
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,ct⟩ := echo_self sym norm zero ff (probe f c)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  have co : CrossReading Q e f d e b o :=
    ⟨.inl (fun _ => Iff.rfl),eb,.inr (fun ⟨s,_,os⟩ => zero s os),t,c,ft,tb,
      (frame_directional sym).mpr (rb_shift_meet sym ce ee),ct,
      fun s ds => ⟨fun h => (dc s ds h).elim,fun h => (zero s h).elim⟩⟩
  have dbl := (corner_cell r ee ff both de df).mp dd
  have other := assoc e b o e e co dbl (corner_one zero fe)
  exact zero e ((diag_unique r both de df other co e).mp ee)


theorem corner_iff (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    (∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t) ↔ ¬ Q d d :=
  ⟨fun ⟨_,ce,dc⟩ => corner_exclusive r zero ee ff fe probe both de df assoc ce dc,
   fun miss => (corner_split r zero ee ff fe probe join both de df assoc).resolve_left miss⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerCollapse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Idempotence at e leaves just one live row on the first axis.
    Solve x ⊕ e = z and x ⊕ b = e. Then
    x ⊕ b = (x ⊕ x) ⊕ b = x ⊕ (x ⊕ b) = z. -/
theorem corner_thin (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (dd : Q d d) (ez : Contact.A Q e z) (zl : Q z l) : Contact.Row Q z e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨x,h⟩ := corner_left r zero ee ff fe probe join de df ez zl
  rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
  · exact diag_unique r both de df h (corner_zero r empty ee fe de df)
  obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee h.1 xs
  have idemp := corner_pair sym pair ex ex ex ((corner_cell r ee ff both de df).mp dd)
  obtain ⟨_,g⟩ := corner_right r zero ee ff fe probe join de df h.1 xs
    (.inl (fun _ => Iff.rfl)) ee
  exact diag_unique r both de df (corner_assoc r ee assoc xs g idemp h) g


/-- A collapse on one axis propagates to every live direction. -/
theorem corner_radial (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (ks : Q k s) (kt : Contact.A Q k t) (tu : Q t u) : Contact.Row Q k t := by
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ks kt tu
  obtain ⟨i,ei⟩ := pair.1.1 e
  obtain ⟨j,ej⟩ := pair.2.1.1 e
  have ie := thin i j (frame_direction.mpr (pair.1.aligned ei)) ((pair.2.2 ei ej).mp ee)
  exact echo_pin sym norm (repeat_paired.mpr pair) ei move ee ((ie e).mpr ee)


/-- Every contact in this case starts from a self-contacting row.
    The conclusion makes no reference to marks. -/
theorem corner_loops (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (xt : Q x t) : Q x x := by
  obtain ⟨v,xv,dir,_⟩ := normalize_target sym norm xt
  have row := corner_radial sym norm ee thin xt ((dir x).mp (.inl (fun _ => Iff.rfl)))
    (sym _ _ xv)
  exact (row x).mpr (sym _ _ xv)


/-- The four possible pairs of readings exhaust the entire table,
    including the possibility of repeated names. -/
theorem corner_rows (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (x : X) : Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d := by
  have read {k} (kk : Q k k) (y : X) (yk : Q y k) (xt : ∃ t, Contact.A Q k t ∧ Q x t) :
      Contact.Agree Q k x y := by
    obtain ⟨t,kt,h⟩ := xt
    have row := corner_radial sym norm ee thin kk kt (sym _ _ h)
    exact (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ ((row x).mpr (sym _ _ h))) yk)
  rcases probe e x with first|miss
  · rcases probe f x with second|silent
    · exact .inr (.inr (.inr (both _ _ (read ee d de first) (read ff d df second))))
    exact .inr (.inl (both _ _ (read ee e ee first)
      (fun t ft => ⟨fun h => (silent t ft h).elim,fun h => (fe t ft h).elim⟩)))
  rcases probe f x with second|silent
  · exact .inr (.inr (.inl (both _ _ (fun t et => ⟨fun h => (miss t et h).elim,
      fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim⟩)
      (read ff f ff second))))
  exact .inl (both _ _ (fun t et => ⟨fun h => (miss t et h).elim,fun h => (zero t h).elim⟩)
    (fun t ft => ⟨fun h => (silent t ft h).elim,fun h => (zero t h).elim⟩))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceSolve
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Compute a diagonal value with an unnormalized second mark.
    Its contact with d suffices. -/
theorem silence_total (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (a b : X) (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ c, CrossReading Q e f d a b c := by
  obtain ⟨t,ft,bt⟩ := echo_project sym norm zero df (probe d b)
  have cross : ∃ x, Contact.Agree Q e a x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee (sym _ _ df) fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) a t (fun h => h)
  obtain ⟨x,ax,tx⟩ := cross
  obtain ⟨c,ec,xc⟩ := echo_project sym norm zero de (probe d x)
  exact ⟨c,ea,eb,ec,t,x,ft,fun i di => (bt i di).symm,fun i ei => (ax i ei).symm,
    fun i fi => (tx i fi).symm,xc⟩


/-- Reach the first unit from any live first value. -/
theorem silence_right (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (a s : X) (ea : Contact.A Q e a) (as' : Q a s) : ∃ b, CrossReading Q e f d a b e := by
  have off : ¬ Contact.A Q e d := fun h => echo_quiet sym norm ee fe h (.inl am_refl) df
  obtain ⟨x,xa,xe⟩ := corner_join sym norm join ee de off
    (corner_hit sym norm ee ea as') ⟨d,.inl am_refl,sym _ _ de⟩
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero (sym _ _ df) (probe f x)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  exact ⟨b,ea,eb,.inl am_refl,t,x,ft,tb,xa,xt,xe⟩


/-- Use the normalizing test of f, without assuming it is f. -/
theorem silence_left (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ez : Contact.A Q e z) (zl : Q z l) : ∃ a, CrossReading Q e f d a e z := by
  have off : ¬ Contact.A Q f d := fun h => fe d h (sym _ _ de)
  have fd := sym _ _ df
  obtain ⟨t,ft,dir,_⟩ := normalize_target sym norm fd
  obtain ⟨x,xf,xz⟩ := corner_join sym norm join fd de off
    ⟨t,(dir f).mp (.inl am_refl),ft⟩ (corner_hit sym norm de ez zl)
  obtain ⟨a,ea,xa⟩ := echo_self sym norm zero ee (probe e x)
  exact ⟨a,ea,.inl am_refl,ez,f,x,.inl am_refl,
    (frame_directional sym).mpr (rb_shift_meet sym fd (sym _ _ de)),xa,xf,xz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceOpposite
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- If the unit law is idempotent then every live row contacts
    itself, including the original unnormalized mark f. -/
theorem silence_loops (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (back : ∀ a s, Contact.A Q e a → Q a s → ∃ b, CrossReading Q e f d a b e)
    (id : CrossReading Q e f d e e e) :
    ∀ x y, Q x y → Q x x := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) : Contact.Row Q i e := by
    obtain ⟨x,h⟩ := silence_left sym norm zero ee fe probe join de df ei ij
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · exact diag_unique r both de df h (corner_zero r empty ee fe de df)
    obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee h.1 xs
    obtain ⟨_,g⟩ := back x s h.1 xs
    have xx := corner_pair sym pair ex ex ex id
    exact diag_unique r both de df (corner_assoc r ee assoc xs g xx h) g
  exact fun _ _ => corner_loops sym norm ee thin


/-- Absorption of a live summand forces idempotence, even before
    a unit on the second direction has been constructed. -/
theorem silence_absorb (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (zl : Q z l) (h : CrossReading Q e f d e z e) : CrossReading Q e f d e e e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨x,xe⟩ := silence_left sym norm zero ee fe probe join de df h.2.1 zl
  have zz : CrossReading Q e f d z z z := by
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · have ze := diag_unique r both de df xe (corner_zero r empty ee fe de df)
      exact corner_name h (am_rev ze) am_refl (am_rev ze)
    exact corner_assoc r ee assoc xs h xe xe
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ee h.2.1 zl
  exact corner_pair sym (rb_shift_back pair) move move move zz


/-- Either f itself is a unit or the first unit has an additive
    opposite. This split does not test f for self-contact. -/
theorem silence_opposite (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c) :
    Q f f ∨ ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have back := silence_right sym norm zero ee fe probe join de df
  have u : Contact.A Q e e := .inl am_refl
  obtain ⟨a,dbl⟩ := fill e e u u
  have done {i j} (h : CrossReading Q e f d e i j) (zj : Origin Q j) :
      ∃ n, CrossReading Q e f d e n o :=
    ⟨i,corner_name h am_refl am_refl (fun t => ⟨fun g => (zj _ g).elim,fun g => (zero _ g).elim⟩)⟩
  rcases echo_cases sym norm ee a with empty|⟨s,as'⟩
  · exact .inr (done dbl empty)
  obtain ⟨b,ab⟩ := back a s dbl.2.2.1 as'
  obtain ⟨z,eb⟩ := fill e b u ab.2.1
  rcases echo_cases sym norm ee z with blank|⟨l,zl⟩
  · exact .inr (done eb blank)
  obtain ⟨v,ez⟩ := fill e z u eb.2.2.1
  have ve := diag_unique r both de df (assoc e b z a v eb dbl ez) ab
  have id := silence_absorb r zero ee fe probe join both de df assoc zl
    (corner_name ez am_refl am_refl ve)
  exact .inl (silence_loops r zero ee fe probe join both de df assoc back id f d (sym _ _ df))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceGroup
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The left identity uses projection in the diagonal direction. -/
theorem silence_blank (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    CrossReading Q e f d o a a := by
  obtain ⟨t,ft,at'⟩ := echo_project sym norm zero df (probe d a)
  have eo : Contact.A Q e o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  exact ⟨eo,ea,ea,t,t,ft,fun i di => (at' i di).symm,
    fun i ei => ⟨fun h => (echo_quiet sym norm (sym _ _ de) fe ei ft (sym _ _ h)).elim,
      fun h => (zero i h).elim⟩,fun _ _ => Iff.rfl,fun i di => (at' i di).symm⟩


/-- Associate with an arbitrary first input, including the blank. -/
theorem silence_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (ab : CrossReading Q e f d a b c) (xa : CrossReading Q e f d x a u)
    (xc : CrossReading Q e f d x c v) : CrossReading Q e f d u b v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee x with blank|⟨s,xs⟩
  · have au := diag_unique r both de df (silence_blank sym norm blank fe probe de df ab.1) xa
    have cv := diag_unique r both de df (silence_blank sym norm blank fe probe de df ab.2.2.1) xc
    exact corner_name ab au am_refl cv
  exact corner_assoc r ee assoc xs ab xa xc


/-- A single paired change is the additive opposite everywhere
    on the axis. This uses commutation of products at one input. -/
theorem silence_negative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (comm : hs_pair_order Q)
    (h : CrossReading Q e f d e n o) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Contact.A Q e x → H x y → CrossReading Q e f d x y o := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have row {x} (zx : Origin Q x) : Contact.Row Q x o :=
    fun t => ⟨fun g => (zx t g).elim,fun g => (zero t g).elim⟩
  rcases echo_cases sym norm ee n with empty|⟨i,ni⟩
  · have bad := diag_unique r both de df (corner_one zero fe)
      (corner_name h am_refl (row empty) am_refl)
    exact (zero e ((bad e).mp ee)).elim
  obtain ⟨_,_,pair,en⟩ := echo_move sym norm ee h.2.1 ni
  refine ⟨_,_,pair,?_⟩
  intro x y ex xy
  rcases echo_cases sym norm ee x with blank|⟨s,xs⟩
  · have silent (k : X) : Contact.A Q k o := .inr (fun g => Exists.elim g (fun t w => zero t w.2))
    have oo : CrossReading Q e f d o o o :=
      ⟨silent e,silent e,silent e,o,o,silent f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    exact corner_name oo (am_rev (row blank)) (am_rev (row ((sc_origin pair xy).mp blank))) am_refl
  obtain ⟨_,_,q,ax⟩ := echo_move sym norm ee ex xs
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  exact corner_name (corner_pair sym q ax nb oz h) am_refl (comm pair q en nb ax xy)
    (row ((sc_origin q oz).mp zero))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceExchange
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two left inverses of the same argument agree. -/
theorem silence_cancel (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (ay : CrossReading Q e f d a y o) (by' : CrossReading Q e f d b y o)
    (yc : CrossReading Q e f d y c o) : Contact.Row Q a b := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have oa := silence_assoc r ee fe probe both de df assoc yc ay (silence_zero zero perp ay.1)
  have ob := silence_assoc r ee fe probe both de df assoc yc by' (silence_zero zero perp by'.1)
  exact diag_unique r both de df oa ob


/-- Commutation of the unnormalized diagonal sum. The proof
    works on rows, before either of the two motions is defined. -/
theorem silence_exchange (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (comm : hs_pair_order Q)
    (opposite : CrossReading Q e f d e n o)
    (ab : CrossReading Q e f d a b c) (ba : CrossReading Q e f d b a v) : Contact.Row Q c v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe := (perp e).1.mp (.inl am_refl)
  obtain ⟨_,_,pair,neg⟩ := silence_negative r zero ee fe both de df comm opposite
  obtain ⟨x,ax⟩ := pair.1.1 a
  obtain ⟨y,by'⟩ := pair.1.1 b
  obtain ⟨z,cz⟩ := pair.1.1 c
  obtain ⟨w,zw⟩ := pair.1.1 z
  have xy := corner_pair sym pair ax by' cz ab
  obtain ⟨u,au⟩ := fill a z ab.1 xy.2.2.1
  have oy := silence_assoc r ee fe probe both de df assoc xy (neg a x ab.1 ax) au
  have uy := diag_unique r both de df oy (silence_blank sym norm zero fe probe de df xy.2.1)
  have ay := corner_name au am_refl am_refl uy
  have vz := silence_assoc r ee fe probe both de df assoc ay ba (neg b y ab.2.1 by')
  exact silence_cancel r zero ee fe probe both de df assoc perp
    (neg c z ab.2.2.1 cz) vz (neg z w xy.2.2.1 zw)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceSquare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Composing the two partners gives one contact-preserving
    transformation in both slots. -/
theorem silence_product (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q) (pair : sc_pair Q H G) :
    sc_pair Q (fun x y => ∃ t, H x t ∧ G t y) (fun x y => ∃ t, H x t ∧ G t y) := by
  have back := sc_swap sym pair
  have prod := sc_join pair back
  refine ⟨prod.1,prod.1,?_⟩
  intro x y i j xi yj
  obtain ⟨a,ya,aj⟩ := yj
  obtain ⟨b,yb⟩ := pair.2.1.1 y
  obtain ⟨c,bc⟩ := pair.1.1 b
  have row := comm pair back ya aj yb bc
  exact (prod.2.2 xi ⟨b,yb,bc⟩).trans (rw_column sym row).symm


/-- On every live direction there are two contacting representatives
    linked by one comparison acting identically on both slots. -/
theorem silence_pair (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (comm : hs_pair_order Q)
    (fs : Q f s) :
    ∃ H u v, sc_pair Q H H ∧ Contact.A Q f u ∧ Contact.A Q f v ∧ H u v ∧ Q u v := by
  obtain ⟨a,fa,dir,_⟩ := normalize_target sym norm fs
  obtain ⟨H,G,u,pair,fu,ua⟩ := ((echo_orbit sym norm fs a).mp
    ((dir f).mp (.inl am_refl))).resolve_left (fun z => z f (sym _ _ fa))
  obtain ⟨v,av⟩ := pair.2.1.1 a
  exact ⟨_,u,v,silence_product sym comm pair,frame_direction.mpr (pair.1.aligned fu),
    frame_direction.mpr ((pair.2.1.2.2 av f).mp (frame_direction.mp ((dir f).mp (.inl am_refl)))),
    ⟨a,ua,av⟩,(pair.2.2 fu av).mp fa⟩


/-- The square fixes every row, because it fixes a positive cell. -/
theorem silence_square (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q) (pair : sc_pair Q H H)
    (uv : H u v) (hit : Q u v) (xi : H x i) (ij : H i j) : Contact.Row Q x j := by
  obtain ⟨w,vw⟩ := pair.1.1 v
  have wv := sym _ _ ((pair.2.2 uv vw).mp hit)
  exact echo_pin sym norm (repeat_paired.mpr (sc_join pair pair)) ⟨v,uv,vw⟩ ⟨i,xi,ij⟩ hit wv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceLive
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The unit and its image have a live sum. Intersect the two
    positive tests and read that intersection along its own direction.
    A normalizing contact there rules out a blank result. -/
theorem silence_live (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (pair : sc_pair Q H H) (fu : Contact.A Q f u) (fv : Contact.A Q f v)
    (uv : H u v) (hit : Q u v) (ea : H e a) :
    ∃ c t, CrossReading Q e f d e a c ∧ Q c t := by
  have off := echo_off sym norm ee fe (.inl am_refl) fv ee (sym _ _ hit)
  obtain ⟨k,ek,vk⟩ := join e v off
  have ke := sym _ _ ek
  have kv := sym _ _ vk
  obtain ⟨t,kt,dir,_⟩ := normalize_target sym norm ke
  have along := (dir k).mp (.inl am_refl)
  obtain ⟨c,ec,kc⟩ := echo_project sym norm zero ke
    (x:=k) (.inl ⟨t,along,kt⟩)
  obtain ⟨w,vw⟩ := pair.1.1 v
  have uw := silence_square sym norm pair uv hit uv vw
  have wa := (diag_pair sym pair vw ea).mpr ((frame_directional sym).mpr (rb_shift_meet sym vk ek))
  have ku := echo_read sym norm (sym _ _ df) fv kv hit
  refine ⟨c,t,unit k a c ke ?_,(kc t along).mp kt⟩
  exact ⟨.inl am_refl,frame_direction.mpr (pair.1.aligned ea),ec,u,k,fu,
    fun i ki => (uw i).trans (wa i ki),(frame_directional sym).mpr (rb_shift_meet sym ke ee),ku,kc⟩


/-- On a pair of contacting representatives the only possible
    involution is the identity. Its action exchanges the summands
    of a live sum and therefore fixes a positive cell. -/
theorem silence_fixed (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (comm : hs_pair_order Q)
    (opposite : CrossReading Q e f d e n o)
    (pair : sc_pair Q H H) (fu : Contact.A Q f u) (fv : Contact.A Q f v)
    (uv : H u v) (hit : Q u v) : Q u u := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,ab⟩ := pair.1.1 a
  have eb := silence_square sym norm pair uv hit ea ab
  obtain ⟨c,t,h,ct⟩ := silence_live sym norm zero ee ((perp e).1.mp (.inl am_refl))
    join df unit pair fu fv uv hit ea
  obtain ⟨i,ci⟩ := pair.1.1 c
  have swapped := corner_name (corner_pair sym pair ea ab ci h) am_refl (am_rev eb) am_refl
  have row := silence_exchange r zero ee perp probe both de df assoc fill comm opposite h swapped
  have eq := echo_pin sym norm (repeat_paired.mpr pair) ci uv ct ((row t).mp ct)
  exact (eq u).mpr (sym _ _ hit)


/-- A second unit is recovered from the comparisons on its
    direction. No self-contact of the initial representative is used. -/
theorem silence_second (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (comm : hs_pair_order Q) :
    ∃ u, Contact.A Q f u ∧ Q u u := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe := (perp e).1.mp (.inl am_refl)
  have fill := silence_total sym norm zero ee fe probe join de df
  rcases silence_opposite r zero ee fe probe join both de df assoc fill with ff|⟨_,opp⟩
  · exact ⟨f,.inl am_refl,ff⟩
  obtain ⟨_,u,_,pair,fu,fv,uv,hit⟩ := silence_pair sym norm comm (sym _ _ df)
  exact ⟨u,fu,silence_fixed r zero ee perp probe join both de df unit assoc fill comm opp
    pair fu fv uv hit⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceTransfer
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Transfer all first arguments to d. Scale a live one from e.
    A blank one leaves the second value unchanged. -/
theorem silence_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (ke : Q k e) (h : CrossReading Q e f k a b c) :
    CrossReading Q e f d a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee a with blank|⟨s,hit⟩
  · obtain ⟨_,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
    have fx := (perp x).2.mpr (fun i ei g => blank i ((xa i ei).mp g))
    obtain ⟨v,fv,dir,_⟩ := normalize_target sym norm (sym _ _ df)
    have same := echo_separate sym norm fv fx ft
      (fun i vi => xt i (local_incidence ((dir i).mpr (local_incidence vi))))
    have bc := echo_separate sym norm (sym _ _ ke) eb ec
      (fun i ki => (tb i ki).symm.trans ((same i).symm.trans (xc i ki)))
    exact corner_name (silence_blank sym norm blank ((perp e).1.mp (.inl am_refl))
      probe de df eb) am_refl am_refl bc
  obtain ⟨_,_,pair,ea⟩ := echo_move sym norm ee h.1 hit
  obtain ⟨i,ib⟩ := pair.1.2.1 b
  obtain ⟨j,jc⟩ := pair.1.2.1 c
  exact corner_pair sym pair ea ib jc (unit k i j ke
    (corner_pair sym (rb_shift_back pair) ea ib jc h))


/-- Replacing the second mark by a live point on its direction
    preserves the entire reading relation. -/
theorem silence_replace (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (fs : Q f s)
    (fu : Contact.A Q f u) (ui : Q u i) (h : CrossReading Q e f k a b c) :
    CrossReading Q e u k a b c := by
  have dir := echo_line sym norm fs fu ui
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨ea,eb,ec,t,x,(dir t).mp ft,tb,xa,fun j uj => xt j ((dir j).mpr uj),xc⟩


/-- At the new joint point we have a total reading. Transfer to d
    and uniqueness there make the change of joint point reversible. -/
theorem silence_reverse (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (fu : Contact.A Q f u) (uu : Q u u) (ke : Q k e) (ku : Q k u)
    (h : CrossReading Q e f d a b c) : CrossReading Q e u k a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have dir := echo_line sym norm (sym _ _ df) fu uu
  have quiet (i : X) (ui : Contact.A Q u i) := (perp e).1.mp (.inl am_refl) i ((dir i).mpr ui)
  obtain ⟨v,g⟩ := silence_total sym norm zero ee quiet probe join ke ku a b h.1 h.2.1
  have g' := silence_replace sym norm uu (local_incidence fu) (sym _ _ df) g
  have vc := diag_unique r both de df (silence_transfer r ee perp probe de df unit ke g') h
  exact corner_name g am_refl am_refl vc

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Blank first input. Transfer at the unit is a special case of
    consistency of the two orders of reading. -/
theorem exact_unit (zero : Origin Q o)
    (fe : ∀ i, Contact.A Q f i → ¬ Q e i)
    (quiet : ∀ i, Contact.A Q f i → ∀ j, Contact.A Q e j → ¬ Q i j)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b := by
  intro k a b ke h
  have keep := h
  obtain ⟨_,ea,_,t,_,ft,ta,_⟩ := keep
  have row : CrossReading Q e f k o a a :=
    ⟨.inr (fun ⟨j,_,oj⟩ => zero j oj),ea,ea,t,t,ft,ta,
      fun i ei => ⟨fun ti => (quiet t ft i ei ti).elim,fun oi => (zero i oi).elim⟩,
      fun _ _ => Iff.rfl,ta⟩
  exact law k o a a e b ke row (corner_one zero fe) h


/-- At k=d the same comparison gives association. The last output
    is constructed before its value is compared. -/
theorem exact_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    ∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v := by
  intro a b z u v az eu ev
  obtain ⟨w,uw⟩ := fill u b eu.2.2.1 az.2.1
  have wv := diag_unique r both de df (law d a b z u w de az eu uw) ev
  exact corner_name uw am_refl am_refl wv


/-- Conversely the two earlier reading laws give the single rule
    at all k meeting e, including k=e. -/
theorem exact_reading (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) :
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  intro k a b z u v ke az eu uv
  have az' := silence_transfer r ee perp probe de df unit ke az
  have uv' := silence_transfer r ee perp probe de df unit ke uv
  obtain ⟨w,ew⟩ := silence_total sym p zero ee ((perp e).1.mp (.inl am_refl))
    probe join de df e z (.inl am_refl) az.2.2.1
  have wv := diag_unique r both de df (assoc a b z u w az' eu ew) uv'
  exact corner_name ew am_refl am_refl wv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceExact
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Restrict the comparison equality to second inputs that have a
    representative. A reading includes just such a representative. -/
theorem silence_forward (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) (k a b : X) (ke : Q k e)
    (h : CrossReading Q e f k e a b) : CrossReading Q e f d e a b := by
  apply (same k a b ke ?_).mp h
  obtain ⟨_,_,_,t,_,ft,ta,_⟩ := h
  exact ⟨t,ft,ta⟩


/-- The reverse implication at k=e and a blank second input pins
    every output to the first unit. -/
theorem silence_return (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (zero : Origin Q o)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (h : CrossReading Q e f d e o v) : Contact.Row Q e v := by
  have fo : Contact.A Q f o := .inr (fun g => Exists.elim g (fun i w => zero i w.2))
  obtain ⟨en,_,ev,_,x,_,_,xe,_,xv⟩ :=
    (same e o v ee ⟨o,fo,fun _ _ => Iff.rfl⟩).mpr h
  exact echo_separate sym norm ee en ev (fun i ei => (xe i ei).symm.trans (xv i ei))


/-- Scale a live input to the unit. The blank remains blank. -/
theorem silence_scale (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (zero : Origin Q o)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (us : Q u s) (h : CrossReading Q e f d u o v) : Contact.Row Q u v := by
  obtain ⟨_,_,pair,eu⟩ := echo_move sym norm ee h.1 us
  obtain ⟨w,wo⟩ := pair.1.2.1 o
  obtain ⟨i,iv⟩ := pair.1.2.1 v
  have row := silence_return sym norm ee ((sc_origin pair wo).mpr zero) same
    (corner_pair sym (rb_shift_back pair) eu wo iv h)
  exact rw_pair_congr pair eu iv row


/-- Set the last summand to zero. Association gives u + 0 = v
    and v + 0 = u. If both are blank their rows agree already. -/
theorem silence_determined (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (a u v : X) (h : CrossReading Q e f d e a u) (g : CrossReading Q e f d e a v) :
    Contact.Row Q u v := by
  have blank (k : X) : Contact.A Q k o := .inr (fun z => Exists.elim z (fun t n => zero t n.2))
  have ea := h.2.1
  have ao : CrossReading Q e f d a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (echo_quiet sym norm ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  rcases echo_cases sym norm ee u with zu|⟨s,us⟩
  · rcases echo_cases sym norm ee v with zv|⟨t,vt⟩
    · exact fun t => ⟨fun hit => (zu t hit).elim,fun hit => (zv t hit).elim⟩
    exact am_rev (silence_scale sym norm ee zero same vt (assoc a o a v u ao g h))
  exact silence_scale sym norm ee zero same us (assoc a o a u v ao h g)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceLaws
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- At every joint contact of the new unit, the same two reading
    laws hold. No second choice of an operation is needed. -/
theorem silence_laws (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fu : Contact.A Q f u) (uu : Q u u) (l : X) (le : Q l e) (lu : Q l u) :
    (∀ k a b, Q k e → CrossReading Q e u k e a b → CrossReading Q e u l e a b) ∧
    (∀ a b z i j, CrossReading Q e u l a b z → CrossReading Q e u l e a i →
      CrossReading Q e u l e z j → CrossReading Q e u l i b j) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have go {k a b c} (ke : Q k e) (h : CrossReading Q e u k a b c) :=
    silence_transfer r ee perp probe de df unit ke
      (silence_replace sym norm uu (local_incidence fu) (sym _ _ df) h)
  have back {a b c} (h : CrossReading Q e f d a b c) :=
    silence_reverse r zero ee perp probe join both de df unit fu uu le lu h
  exact ⟨fun _ _ _ ke h => back (go ke h),fun a b z i j h p q =>
    back (assoc a b z i j (go le h) (go le p) (go le q))⟩


/-- In the recovered frame the geometrically defined silent
    direction is unchanged, including its separating property. -/
theorem silence_frame (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (comm : hs_pair_order Q) :
    ∃ u, Q u u ∧ (∀ b, Contact.A Q u b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q u i j → Contact.Row Q i j) ∧
    ∀ l, Q l e → Q l u →
    (∀ k a b, Q k e → CrossReading Q e u k e a b → CrossReading Q e u l e a b) ∧
    (∀ a b z i j, CrossReading Q e u l a b z → CrossReading Q e u l e a i →
      CrossReading Q e u l e z j → CrossReading Q e u l i b j) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have both := silence_rows r zero ee probe perp de df unit assoc
  obtain ⟨u,fu,uu⟩ := silence_second r zero ee perp probe join both de df unit assoc comm
  have dir := echo_line sym norm (sym _ _ df) fu uu
  exact ⟨u,uu,fun b ub => (perp e).1.mp (.inl am_refl) b ((dir b).mpr ub),
    fun i j first second => both i j first (fun t ft => second t ((dir t).mp ft)),
    silence_laws r zero ee perp probe join both de df unit assoc fu uu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilencePolar
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- One direction is given as the silent set of e. The reverse
    direction follows from exact return, association, and separation. -/
theorem silence_polar (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (df : Q d f)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  have both := silence_separate r zero ee probe orth df (silence_forward same)
    (silence_determined sym norm zero ee fe same assoc)
  exact silence_perp r zero ee (sym _ _ df) fe probe both


/-- Conversely, on the represented second inputs, the original
    transfer is an equivalence. This also covers k=e, where only
    blank second readings are possible. -/
theorem silence_exact (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (k a b : X) (ke : Q k e) (rep : ∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) :
    CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b := by
  refine ⟨unit k a b ke,?_⟩
  intro h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,ta⟩ := rep
  have cross : ∃ x, Contact.Agree Q e e x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee (sym _ _ df) fe (fun l i go => go (probe l i))
      (fun i j off go => go (join i j off)) e t (fun g => g)
  obtain ⟨x,ex,tx⟩ := cross
  obtain ⟨v,ev,xv⟩ := echo_project sym norm zero ke (probe k x)
  have g : CrossReading Q e f k e a v :=
    ⟨h.1,h.2.1,ev,t,x,ft,ta,fun i ei => (ex i ei).symm,fun i fi => (tx i fi).symm,xv⟩
  exact corner_name g am_refl am_refl (diag_unique r both de df (unit k a v ke g) h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Exact return on represented inputs recovers the reciprocal
    direction identity used in the geometric construction. -/
theorem silence_mutual (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,project,join,cycle,f,orth,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym norm ee fe project
  obtain ⟨d,de,df⟩ := silence_joint sym norm ee orth join
  obtain ⟨same,assoc⟩ := laws d de df
  have perp := silence_polar r zero ee probe orth df same assoc
  exact ⟨r,ee,project,join,cycle,f,perp,fun i ie if' =>
    ⟨silence_forward (laws i ie if').1,(laws i ie if').2⟩⟩


/-- No row-separation or second-unit assumption. This implication
    also works for the exceptional four-row model. -/
theorem silence_supply (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,project,join,cycle,f,perp,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym norm ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym norm ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  exact ⟨r,ee,project,join,cycle,silence_frame r zero ee perp probe join de df unit assoc
    ((diag_products r ee).mpr cycle)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerBoolean
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The collapsed table has precisely the intersection rule on
    two bits. Repeated names do not affect the formula. -/
theorem corner_boolean (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (de : Q d e) (df : Q d f) (dd : Q d d)
    (rows : ∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d)
    (x y : X) :
    Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f) := by
  have ef := fe f (.inl (fun _ => Iff.rfl))
  rcases rows x with h|h|h|h
  · exact ⟨fun xy => (zero y ((h y).mp xy)).elim,fun b => b.elim
      (fun a => (zero e ((h e).mp a.1)).elim) (fun a => (zero f ((h f).mp a.1)).elim)⟩
  · exact ⟨fun xy => .inl ⟨(h e).mpr ee,sym _ _ ((h y).mp xy)⟩,fun b => b.elim
      (fun a => (h y).mpr (sym _ _ a.2)) (fun a => (ef ((h f).mp a.1)).elim)⟩
  · exact ⟨fun xy => .inr ⟨(h f).mpr ff,sym _ _ ((h y).mp xy)⟩,fun b => b.elim
      (fun a => (ef (sym _ _ ((h e).mp a.1))).elim) (fun a => (h y).mpr (sym _ _ a.2))⟩
  have xe := (h e).mpr de
  have xf := (h f).mpr df
  rcases rows y with g|g|g|g
  · exact ⟨fun xy => (zero x ((g x).mp (sym _ _ xy))).elim,fun b => b.elim
      (fun a => (zero e ((g e).mp a.2)).elim) (fun a => (zero f ((g f).mp a.2)).elim)⟩
  · exact ⟨fun _ => .inl ⟨xe,(g e).mpr ee⟩,fun _ => sym _ _ ((g x).mpr (sym _ _ xe))⟩
  · exact ⟨fun _ => .inr ⟨xf,(g f).mpr ff⟩,fun _ => sym _ _ ((g x).mpr (sym _ _ xf))⟩
  exact ⟨fun _ => .inl ⟨xe,(g e).mpr de⟩,
    fun _ => (h y).mpr (sym _ _ ((g d).mpr dd))⟩


/-- No assumption of a fifth row, a turn or a negative scalar.
    The same joint tests give a complete constructive alternative. -/
theorem corner_alternative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ((∀ x y, Q x y → Q x x) ∧
      (∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d) ∧
      (∀ x y, Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f))) ∨
    (¬ Q d d ∧ ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases corner_split r zero ee ff fe probe join both de df assoc with dd|h
  · have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) :=
      corner_thin r zero ee ff fe probe join both de df assoc dd ei ij
    have rows := corner_rows sym norm zero ee ff fe probe both de df thin
    exact .inl ⟨fun _ _ => corner_loops sym norm ee thin,rows,
      corner_boolean sym zero ee ff fe de df dd rows⟩
  exact .inr ⟨(corner_iff r zero ee ff fe probe join both de df assoc).mp h,h⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagLaws
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Constancy of the reading with first input e and association
    with e as first summand give the two restricted tests. -/
theorem diag_tests (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  have total := echo_step r zero ee ff fe probe join
  intro k x a u v ke which ea xa xu av
  have ev := diag_axis r ee fe both ea av
  have av' := (diag_one r ee fe both de df ea ev).mpr av
  have ux : Contact.Agree Q f u x := fun i fi => xu.elim fun _ h => (h.2.2.1 i fi).symm
  rcases which with rfl|fx
  · obtain ⟨l,el,xl⟩ := echo_self sym norm zero ee (probe e x)
    obtain ⟨t,ft,xt⟩ := echo_self sym norm zero ff (probe f x)
    obtain ⟨b,eb,tb⟩ := echo_project sym norm zero ke (probe _ t)
    obtain ⟨w,lw⟩ := total l
    have ew := diag_axis r ee fe both el lw
    have up := (echo_agree r one xu lw).1 xl
    have sum := assoc l b a w v ⟨el,eb,ea,t,x,ft,tb,xl,xt,xa⟩
      ((diag_one r ee fe both ke df el ew).mpr lw) av'
    exact diag_value r both df sum up (fun i fi => (ux i fi).trans (xt i fi)) ft tb
  have oe := step_unit ee zero sym total ((spin_quiet sym).mpr fe)
  have ue := (echo_agree r one xu oe).1 (fun i ei =>
    ⟨fun h => (echo_quiet sym norm ee fe ei fx (sym _ _ h)).elim,fun h => (zero i h).elim⟩)
  obtain ⟨b,eb,ub⟩ := echo_project sym norm zero ke (probe k u)
  have bval := unit k a b ke ⟨.inl (fun _ => Iff.rfl),ea,eb,x,u,fx,xa,ue,ux,ub⟩
  have bv := diag_unique r both de df bval av'
  exact fun i ki => (ub i ki).trans (bv i)


/-- Conversely, each geometric law is recovered from precisely
    its corresponding restricted test. No selected kernel is used. -/
theorem diag_laws (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  constructor
  · rintro k a b ke ⟨_,ea,eb,t,x,ft,ta,xe,xt,xb⟩
    have tx := diag_unit r zero ee fe de df ft ((xe e (.inl (fun _ => Iff.rfl))).mpr ee) xt
    obtain ⟨v,av⟩ := total a
    have xv := test k t a x v ke (.inr ft) ea ta tx av
    have ev := diag_axis r ee fe both ea av
    have vb := echo_separate sym norm (sym _ _ ke) ev eb
      (fun i ki => (xv i ki).symm.trans (xb i ki))
    exact (diag_one r ee fe both de df ea eb).mpr (step_output av vb)
  rintro a b c u v ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ au cv
  have first := (diag_one r ee fe both de df ea au.2.2.1).mp au
  have last := (diag_one r ee fe both de df ec cv.2.2.1).mp cv
  obtain ⟨y,xy⟩ := total x
  have yu := (echo_agree r one xy first).1 xa
  have yv := test d x c y v de (.inl rfl) ec xc xy last
  exact ⟨au.2.2.1,eb,cv.2.2.1,t,y,ft,tb,yu,
    fun i fi => xy.elim fun _ h => (h.2.2.1 i fi).symm.trans (xt i fi),yv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every live reference has access to its entire direction by
    paired changes, including rows without self-contact. -/
theorem diag_reach (sym : ∀ x y, Q x y → Q y x) (norm : Normalizes Q)
    (kt : Q k t) (a : X) (ka : Contact.A Q k a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H k a := by
  rcases echo_cases sym norm kt a with z|⟨i,ai⟩
  · exact .inl z
  exact .inr (echo_move sym norm kt ka ai)


/-- Total cell reproduction precedes both displacements and turns.
    For a blank second input the whole comparison reads the blank. -/
theorem diag_whole (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) : WholeReading Q e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all => fe e (local_incidence (all f)) ee
  refine (raw_whole sym ee).mpr ⟨run,?_⟩
  intro x y
  rcases echo_cases sym norm ee y with blank|⟨i,yi⟩
  · exact ⟨o,raw_of_match sym ee run (.inr (fun ⟨t,_,ot⟩ => zero t ot))
      (fun _ _ _ a b _ _ => ⟨fun h => (blank a (sym _ _ h)).elim,
        fun h => (zero b (sym _ _ h)).elim⟩)⟩
  have vis : sx_quiet Q y x ∨ ∃ H G i, sc_pair Q H G ∧ H y i ∧ Q x i := by
    rcases probe y x with ⟨t,yt,xt⟩|miss
    · obtain ⟨_,_,g,h⟩ := echo_move sym norm yi yt (sym _ _ xt)
      exact .inr ⟨_,_,t,g,h,xt⟩
    exact .inl ((spin_quiet sym).mpr miss)
  obtain ⟨a,ea,m⟩ := spin_name sym ee off run zero ee vis
  exact ⟨a,raw_of_match sym ee run ea m⟩


/-- At a point contacting e, a raw value on the first axis is
    exactly the projection in that point's direction. -/
theorem diag_read (sym : ∀ x y, Q x y → Q y x) (norm : Normalizes Q)
    (ee : Q e e) (whole : WholeReading Q e) (ke : Q k e) (ea : Contact.A Q e a) :
    Contact.Match Q k x e a ↔ Contact.Agree Q k x a := by
  have unit := early_unit_match sym ee whole ke ea
  have test := spin_agree (x:=x) (y:=a) sym (diag_reach sym norm ke)
  exact ⟨fun m => test.mp (raw_chain m (raw_flip unit)),
    fun h => raw_chain (test.mpr h) unit⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagScale
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Paired commutation moves a comparison to the inverse partner.
    This is where cyclicity under products enters the construction. -/
theorem diag_scale (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (xy : H x y) (vu : G v u)
    (m : Contact.Match Q u s t x) : Contact.Match Q v s t y := by
  intro A B test i j vi tj
  have back := rb_shift_back (sc_swap sym pair)
  obtain ⟨a,at'⟩ := back.1.1 t
  obtain ⟨b,ab⟩ := test.1.1 a
  obtain ⟨l,jl⟩ := back.1.1 j
  have bl := comm back (repeat_paired.mp test) at' ab tj jl
  have read := m _ _ (repeat_paired.mpr (sc_join back (repeat_paired.mp test)))
    i b ⟨v,vu,vi⟩ ⟨a,at',ab⟩
  exact read.trans ((bl x).trans ((sc_swap sym pair).2.2 jl xy))


theorem diag_extend (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (xy : H x y) (vu : G v u)
    (xu : PathTurn Q f e x u) : PathTurn Q f e y v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  refine ⟨(spin_quiet sym).mp (spin_silent sym pair xy vu ((spin_quiet sym).mpr xu.1)),?_⟩
  intro p q pf qe pq
  exact (incidence_match sym ee axis).mp (diag_scale sym comm pair xy vu
    ((incidence_match sym ee axis).mpr (xu.2 p q pf qe pq)))


/-- A comparison at the reference pins the image of any axial
    input a, including the blank. It gives every comparison at b. -/
theorem diag_axial (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (ff : Q f f)
    (comm : hs_pair_order Q)
    (fj : Contact.A Q f j) (jj : Q j j) (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (m : Contact.Match Q b j e a) (n : Contact.Match Q j s t e) :
    Contact.Match Q b s t a := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee a with z|⟨i,ai⟩
  · have zb : Origin Q b := by
      intro l bl
      obtain ⟨_,_,g,h⟩ := echo_move sym norm bl
        ((echo_line sym norm ff fb bl j).mp fj) jj
      obtain ⟨u,eu⟩ := g.1.1 e
      exact z u (sym _ _ ((m _ _ (repeat_paired.mpr g) j u h eu).mp jj))
    intro A B test i k bi _
    have zi := (sc_origin (repeat_paired.mp test) bi).mp zb
    exact ⟨fun h => (zi s h).elim,fun h => (z k (sym _ _ h)).elim⟩
  obtain ⟨_,_,g,h⟩ := echo_move sym norm ee ea ai
  obtain ⟨w,bw⟩ := g.2.1.1 b
  obtain ⟨y,ey⟩ := g.2.1.1 e
  have wj := (m _ _ (repeat_paired.mpr (sc_swap sym g)) w y bw ey).mpr
    (sym _ _ ((g.2.2 h ey).mp ee))
  have fw := frame_direction.mpr ((g.2.1.2.2 bw f).mp (frame_direction.mp fb))
  have jw := ge_touch (frame_direction.mp ((echo_line sym norm ff fj jj w).mp fw)) jj wj
  exact diag_scale sym comm g h bw (spin_change jw n)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagPencil
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Each row meeting f is a translate of f by its own e reading. -/
theorem diag_translate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f)) (pf : Q p f) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e p a ∧ AxisSum Q f o a f p := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have total := (lift_equality.mp eq).1
  have oe := step_unit ee zero sym total ((spin_quiet sym).mpr fe)
  obtain ⟨a,ea,pa⟩ := step_project total p
  obtain ⟨y,M,m,oa,fy⟩ := axis_sum_total sym ee zero (echo_run sym norm ee fe)
    slide oe (frame_direction.mp ea) f
  have fo : Contact.Agree Q e f o := fun t et =>
    ⟨fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  have ya := (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e ee) fy oa).mp ((frame_directional sym).mp fo))
  have fp := (frame_directional sym).mpr (rb_shift_meet sym ff pf)
  have keep := (frame_directional sym).mpr (m.along fy)
  have yp := lift_two_axes eq y p (fun t et => (ya t et).trans (pa t et).symm)
    (fun t ft => (keep t ft).symm.trans (fp t ft))
  exact ⟨a,ea,pa,axis_sum_move sym ⟨M,m,oa,fy⟩ am_refl am_refl yp⟩


/-- A normalized test perpendicular to p always exists. Pull the blank
    back through the translate giving p, then join that predecessor to f. -/
theorem diag_pencil (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f)) (pf : Q p f) :
    ∃ q, Q q e ∧ ∀ t, Contact.A Q p t → ¬ Q q t := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,_,m,_,fp⟩ := diag_translate r zero ee ff fe eq slide pf
  obtain ⟨n,no⟩ := m.toParallel.onto o
  have aux : ∃ q, Q q e ∧ Contact.Agree Q q f n := by
    rcases probe e n with ⟨i,_,ni⟩|miss
    · have en := (spin_axis sym ee (echo_run sym norm ee fe) eq ((spin_quiet sym).mpr fe)).mp
        (show sx_quiet Q f n from fun t ft nt => zero t ((m.along no t ft).mp nt))
      obtain ⟨k,nk,fk⟩ := join n f (echo_off sym norm ee fe en (.inl (fun _ => Iff.rfl)) ni ff)
      obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee en ni
      obtain ⟨q,qk⟩ := pair.2.1.2.1 k
      have qe := sym _ _ ((pair.2.2 h qk).mpr nk)
      exact ⟨q,qe,echo_read sym norm qe (frame_direction.mpr (pair.2.1.aligned qk)) fk nk⟩
    exact ⟨e,ee,fun t et => ⟨fun h =>
      (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim,
      fun h => (miss t et h).elim⟩⟩
  obtain ⟨q,qe,fn'⟩ := aux
  have po := (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e qe) fp no).mp ((frame_directional sym).mp fn'))
  have qp : ∀ t, Contact.A Q q t → ¬ Q p t := fun t qt h => zero t ((po t qt).mp h)
  exact ⟨q,qe,fun t pt h => echo_quiet sym norm pf qp pt (.inl (fun _ => Iff.rfl)) (sym _ _ h)⟩


/-- A scaling taking e to its predecessor exchanges the two.
    Apply the scaled unit step in reverse and compare its input at zero. -/
theorem diag_flip (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (oe : LocalStep Q e f o e) (no : LocalStep Q e f n o)
    (pair : sc_pair Q H G) (en : H e n) (ny : H n y) : Contact.Row Q y e := by
  obtain ⟨b,ob⟩ := pair.1.1 o
  have zb := (sc_origin pair ob).mp zero
  have bo : SameRow Q b o := fun t => ⟨fun h => (zb t h).elim,fun h => (zero t h).elim⟩
  have sum := axis_sum_pair sym zero pair (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) en ny ob
  obtain ⟨z,zy⟩ := slide.toParallel.onto y
  have zb' := single (show AxisSum Q f o n y z from ⟨_,axis_slide_back slide,no,zy⟩) sum
  exact pmx_row sym (pmx_of slide.toParallel) zy oe (am_trans zb' bo)


/-- Apply the predecessor scaling at an arbitrary normalized pair.
    The two orders of applying it and the scale taking e to a agree. -/
theorem diag_negative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (comm : hs_pair_order Q) (no : LocalStep Q e f n o)
    (pair : sc_pair Q H G) (en : H e n) (fj : H f j)
    (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) :
    Contact.Match Q j q p e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨a,ea,pa,T,m,oa,fp⟩ := diag_translate r zero ee ff fe eq slide pf
  have aj : Contact.A Q f j := frame_direction.mpr (pair.1.aligned fj)
  rcases echo_cases sym norm ee a with blank|⟨i,ai⟩
  · have row := lift_two_axes eq p f (fun t et => ⟨fun h => (blank t ((pa t et).mp h)).elim,
      fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim⟩)
      ((frame_directional sym).mpr (rb_shift_meet sym pf ff))
    have pj := (echo_line sym norm ff (show Contact.A Q f p from .inl row) pf j).mp aj
    intro A B test l k jl pk
    have pl := (test.1.2.2 jl p).mp pj
    have fk := (test.1.2.2 pk f).mp (.inl row)
    exact ⟨fun h => (pq l pl (sym _ _ h)).elim,fun h => (fe k fk (sym _ _ h)).elim⟩
  have oe := step_unit ee zero sym (lift_equality.mp eq).1 ((spin_quiet sym).mpr fe)
  obtain ⟨_,_,sc,ha⟩ := echo_move sym norm ee ea ai
  obtain ⟨b,nb⟩ := sc.1.1 n
  obtain ⟨w,ow⟩ := sc.1.1 o
  have zw := (sc_origin sc ow).mp zero
  have sum := axis_sum_pair sym zero sc (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) ha nb ow
  obtain ⟨z,bz⟩ := m.toParallel.total b
  have row := single (show AxisSum Q f o a b z from ⟨T,m,oa,bz⟩) sum
  have qp : ∀ t, Contact.A Q q t → ¬ Q p t := fun t qt h =>
    echo_quiet sym norm qe pq qt (.inl (fun _ => Iff.rfl)) (sym _ _ h)
  have pz : Contact.Agree Q q p z := fun t qt =>
    ⟨fun h => (qp t qt h).elim,fun h => (zw t ((row t).mp h)).elim⟩
  have fb := (frame_directional sym).mpr ((m.toParallel.compare (fun z => z e qe) fp bz).mpr
    ((frame_directional sym).mp pz))
  obtain ⟨y,ny⟩ := pair.1.1 n
  obtain ⟨u,bu⟩ := pair.1.1 b
  obtain ⟨v,yv⟩ := sc.1.1 y
  have ye := diag_flip sym zero slide single oe no pair en ny
  have va := rw_pair_congr sc yv ha ye
  have uv := comm sc pair nb bu ny yv
  have ju := (diag_pair sym pair fj bu).mpr fb
  have ja : Contact.Agree Q q j a := fun t qt => (ju t qt).trans ((uv t).trans (va t))
  have same : Contact.Match Q j q a q := raw_transpose sym
    (fun _ _ test _ _ qi qk => (hs_read_aligned sym ((frame_directional sym).mp ja)
      ((repeat_paired.mp test).1.aligned qi)).trans
        (sc_row (repeat_paired.mp test) qi qk a))
  have eqe := (frame_directional sym).mpr (rb_shift_meet sym qe ee)
  apply raw_chain same
  intro A B test l k al pk
  have el := (test.1.2.2 al e).mp ea
  have kl := (diag_pair sym (repeat_paired.mp test) pk al).mpr pa
  exact (show Q l q ↔ Q l e from
    ⟨fun h => sym _ _ ((eqe l el).mp (sym _ _ h)),fun h => sym _ _ ((eqe l el).mpr (sym _ _ h))⟩).trans
      (kl e (.inl (fun _ => Iff.rfl))).symm


/-- The perpendicular image of the unit is the f reading of the second
    corner. The diagonal comparison proves that this image contacts itself. -/
theorem diag_first (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (comm : hs_pair_order Q) (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∃ j, Contact.A Q f j ∧ Q j j ∧ LocalStep Q e f j c ∧ PathTurn Q f e e j := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have quiet := (spin_quiet sym).mpr fe
  have proj := fun x => echo_self sym norm zero ff (probe f x)
  obtain ⟨j,fj,cj⟩ := proj c
  have jc := diag_unit r zero ee fe de df fj ce cj
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  have oe := step_unit ee zero sym (lift_equality.mp eq).1 quiet
  have live : ¬ Origin Q n := by
    intro blank
    have ne : Contact.Agree Q e n o := fun t _ =>
      ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
    have bad := ((lift_equality.mp eq).2 e n o o e no oe).mp ne
    exact zero e ((bad e (.inl (fun _ => Iff.rfl))).mpr ee)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym ee run (frame_direction.mp en)).resolve_left live
  obtain ⟨i,fi⟩ := pair.1.1 f
  have fo := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have ni := (diag_pair sym pair fi h).mpr fo
  have nj := ((lift_equality.mp eq).2 d n j o c no jc).mpr
    (fun t dt => ⟨fun h => (zero t h).elim,fun h => (dc t dt h).elim⟩)
  have ij := echo_separate sym norm (sym _ _ df) (frame_direction.mpr (pair.1.aligned fi)) fj
    (fun t dt => (ni t dt).trans (nj t dt))
  have compare := fun p q (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) =>
    spin_change ij (diag_negative r zero ee ff fe eq slide single comm no pair h fi pf qe pq)
  have hit := (compare d c df ce dc Eq Eq (repeat_paired.mpr (sc_refl Q)) j d rfl rfl).mpr de
  refine ⟨j,fj,(cj j fj).mp (sym _ _ hit),jc,fun t et h =>
    echo_quiet sym norm ee fe et fj (sym _ _ h),?_⟩
  intro p q pf qe pq
  exact (incidence_match sym ee (normalize_axis sym norm ee)).mp (compare p q pf qe pq)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagLeft
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The unit step adds one to the first argument of a comparison
    at any s contacting e. The shared direction d transfers the
    argument to the other slot without assuming conjugate additivity. -/
theorem diag_left (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (whole : WholeReading Q e) (se : Q s e)
    (xy : LocalStep Q e f x y) (wz : LocalStep Q e f w z)
    (m : RawRead Q e x s w) : Contact.Match Q y s e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have h := (spin_quiet sym).mpr fe
  have reach := diag_reach sym norm ff
  obtain ⟨a,ea,xa⟩ := echo_project sym norm zero se (probe s x)
  obtain ⟨b,fb,ab⟩ := echo_project sym norm zero df (probe d a)
  obtain ⟨i,ai⟩ := (lift_equality.mp eq).1 a
  obtain ⟨k,bk⟩ := (lift_equality.mp eq).1 b
  have ei := diag_axis r ee fe (lift_two_axes eq) ea ai
  have ez := diag_axis r ee fe (lift_two_axes eq) m.1 wz
  obtain ⟨ke,keep⟩ := spin_step_axis sym ee run h eq reach fb bk
  have fd := diag_unit r zero ee fe de df (.inl (fun _ => Iff.rfl)) de
    ((frame_directional sym).mpr (rb_shift_meet sym df ff))
  have same {u v l : X} (el : Contact.A Q e l)
      (su : Contact.Agree Q s u l) (dv : Contact.Agree Q d l v) :
      Contact.Match Q u s v d :=
    raw_transpose sym (raw_chain ((diag_read sym norm ee whole se el).mpr su)
      (raw_flip ((diag_read sym norm ee whole de el).mpr (fun t dt => (dv t dt).symm))))
  have bd : Contact.Match Q b d k f := by
    have df' := (frame_directional sym).mpr (rb_shift_meet sym df ff)
    have bf := (spin_agree sym reach).mpr keep
    refine raw_chain ?_ (raw_transpose sym bf)
    intro A B pair u v bu bv
    have fu := (pair.1.2.2 bu f).mp fb
    exact (show Q u d ↔ Q u f from ⟨fun t => sym _ _ ((df' u fu).mp (sym _ _ t)),
      fun t => sym _ _ ((df' u fu).mpr (sym _ _ t))⟩).trans
      (sc_row (repeat_paired.mp pair) bu bv f)
  have kf := raw_chain (raw_flip (raw_chain (same ea xa ab) bd)) m.2.1
  have read := (diag_read sym norm ee whole ke m.1).mp kf
  have up := (lift_equality.mp eq).2
  have kd := (diag_read sym norm ee whole ke ez).mpr ((up k f w d z fd wz).mp read)
  exact raw_chain (same ei ((up s x a y i xy ai).mp xa) ((up d a b i k ai bk).mp ab)) kd

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagSlide
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A change preserving comparisons at live directions is enough
    for the forward test restricted to the unit column. -/
theorem diag_forward (h : ContactForward Q f M) : StepForward Q e f M :=
  ⟨h.1,fun ke _ xu av => h.2.1 (fun z => z e ke) xu av,h.2.2⟩


/-- Inverting at the blank supplies predecessors everywhere. -/
theorem diag_slide (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (en : Contact.A Q e n) (no : LocalStep Q e f n o) : Slide Q f (LocalStep Q e f) := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have both := lift_two_axes eq
  have m := diag_forward (e:=e) (lift_step sym eq)
  obtain ⟨N,g,_,left⟩ := cancel_left sym ee run zero m h both en no
  obtain ⟨w,ow⟩ := g.1 o
  have wo := step_input (fun t _ => left n o w no ow t) (fun t _ => left n o w no ow t) no
  refine ⟨⟨m.1,?_,?_⟩,m.2.2⟩
  · intro y
    obtain ⟨x,yx⟩ := g.1 y
    obtain ⟨z,xz⟩ := m.1 x
    have yz := cancel_identity sym ee run zero m.1 both (fun _ => cancel_axis sym ee run m.1 both h)
      (cancel_then g m) ⟨w,ow,wo⟩ ⟨x,yx,xz⟩
    exact ⟨x,step_output xz (fun t => (yz t).symm)⟩
  intro k x y u v _ xu yv
  exact (frame_directional sym).symm.trans (((lift_equality.mp eq).2 k x y u v xu yv).trans
    (frame_directional sym))


/-- Rigidity of a displacement with specified value at the blank,
    without a perpendicular action or any commutative law. -/
theorem diag_single (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (ab : AxisSum Q f o a x u) (ac : AxisSum Q f o a x v) : SameRow Q u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have both := lift_two_axes eq
  have total := (lift_equality.mp eq).1
  obtain ⟨M,m,ma,mx⟩ := ab
  obtain ⟨N,n,na,nx⟩ := ac
  obtain ⟨b,bu⟩ := n.toParallel.onto u
  have s := axis_slide_chain m (axis_slide_back n)
  have g := diag_forward (Q:=Q) (e:=e) (f:=f) (M:=fun x z => ∃ y, M x y ∧ N z y)
    ⟨s.toParallel.total,fun nk h l => (s.toParallel.compare nk h l).mp,s.along⟩
  have xb := cancel_identity sym ee run zero total both
    (fun _ => cancel_axis sym ee run total both h) g ⟨a,ma,na⟩ ⟨u,mx,bu⟩
  exact pmx_row sym (pmx_of n.toParallel) bu nx (am_rev xb)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagOrder
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The two orders of arbitrary paired changes are detected at one
    positive entry. Only the diagonal direction needs turn tests.
    At the normalized points ordinary silence suffices. -/
theorem diag_order (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (pencil : ∀ p, Q p f → ∃ q, Q q e ∧ ∀ t, Contact.A Q p t → ¬ Q q t)
    (turn : ∀ x, Contact.A Q d x → ∃ v, PathTurn Q f e x v) : hs_pair_order Q := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have axis := normalize_axis sym p ee
  obtain ⟨c,dc⟩ := turn d (.inl (fun _ => Iff.rfl))
  intro H G A B y a b l m pair other ya ab yl lm
  obtain ⟨i,id'⟩ := other.2.1.2.1 d
  have off : ¬ Contact.A Q i f := by
    intro h
    have fd := frame_direction.mpr ((other.2.1.2.2 id' f).mp
      (frame_direction.mp (local_incidence h)))
    exact fe d fd (sym _ _ de)
  obtain ⟨s,is',fs⟩ := join i f off
  obtain ⟨q,qe,sq⟩ := pencil s (sym _ _ fs)
  obtain ⟨t,st⟩ := other.1.1 s
  have td := (other.2.2 st id').mp (sym _ _ is')
  obtain ⟨x,dx⟩ := pair.2.1.1 d
  obtain ⟨v,xv⟩ := turn x (frame_direction.mpr (pair.2.1.aligned dx))
  obtain ⟨w,vw⟩ := pair.1.1 v
  have cw := diag_pull r zero ee ff fe probe eq de df dc (sc_swap sym pair) dx xv vw
  obtain ⟨u,su⟩ := pair.1.1 s
  obtain ⟨k,uk⟩ := other.1.1 u
  obtain ⟨j,tj⟩ := pair.1.1 t
  obtain ⟨n,cn⟩ := other.1.1 c
  obtain ⟨z,wz⟩ := other.1.1 w
  have nq := ((incidence_match sym ee axis).mpr (dc.2 s q (sym _ _ fs) qe sq)
    _ _ (repeat_paired.mpr other) n t cn st).mpr td
  have zq := (rw_pair_congr other cn wz cw q).mp nq
  have kx := ((incidence_match sym ee axis).mpr (xv.2 s q (sym _ _ fs) qe sq)
    _ _ (repeat_paired.mpr (sc_join pair other)) z k ⟨w,vw,wz⟩ ⟨u,su,uk⟩).mp zq
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,su,uk⟩ ⟨t,st,tj⟩ kx ((pair.2.2 tj dx).mp td) ⟨a,ya,ab⟩ ⟨l,yl,lm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagAddition
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Invert the unit displacement just once. Equivariance and the
    newly established order law give one negation for the whole axis. -/
theorem diag_negate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Contact.A Q e x → H x y → AxisSum Q f o x y o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have quiet := (spin_quiet sym).mpr fe
  have oe := step_unit ee zero sym slide.toParallel.total quiet
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en := (cancel_axis sym ee run slide.toParallel.total (lift_two_axes eq) quiet).mp
    (show sx_quiet Q f n from fun t ft h => zero t ((slide.along no t ft).mp h))
  have row {x} (zx : Origin Q x) : SameRow Q o x :=
    fun t => ⟨fun h => (zero t h).elim,fun h => (zx t h).elim⟩
  obtain ⟨_,_,g,hn⟩ := (contact_reach sym ee run (frame_direction.mp en)).resolve_left
    (fun zn => zero e ((pmx_row sym (pmx_of slide.toParallel) oe no (row zn) e).mp ee))
  refine ⟨_,_,g,?_⟩
  intro x y ex xy
  rcases contact_reach sym ee run (frame_direction.mp ex) with zx|⟨_,_,q,ax⟩
  · exact axis_sum_move sym (axis_sum_left o f o) (row zx) (row ((sc_origin g xy).mp zx)) am_refl
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  have xb := axis_sum_pair sym zero q (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) ax nb oz
  exact axis_sum_move sym xb am_refl (comm g q hn nb ax xy)
    (am_rev (row ((sc_origin q oz).mp zero)))


theorem diag_join (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z) :
    AxisSum Q f o c x z := by
  obtain ⟨_,m,ma,bc⟩ := ab
  obtain ⟨_,n,nb,xy⟩ := bx
  obtain ⟨u,yu⟩ := m.toParallel.total y
  have uz := single ⟨_,m,ma,yu⟩ ay
  exact ⟨_,axis_slide_chain n (axis_slide_sat m),⟨b,nb,c,bc,am_refl⟩,y,xy,u,yu,uz⟩


/-- Axis addition is commutative before any turn off the diagonal
    has been constructed. Negation preserves sums and gives inverses. -/
theorem diag_add (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ab : AxisSum Q f o a b c) :
    AxisSum Q f o b a c := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have quiet := (spin_quiet sym).mpr fe
  have oe := step_unit ee zero sym slide.toParallel.total quiet
  have single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v :=
    fun {_ _ _ _} => diag_single r zero ee fe eq
  have ec : Contact.A Q e c := by
    obtain ⟨_,m,_,bc⟩ := ab
    have axis (i : X) := cancel_axis (x:=i) sym ee run slide.toParallel.total (lift_two_axes eq) quiet
    exact (axis c).mp (fun t ft h => (axis b).mpr eb t ft ((m.along bc t ft).mpr h))
  obtain ⟨_,_,g,neg⟩ := diag_negate r zero ee fe eq slide comm
  obtain ⟨x,ax⟩ := g.1.1 a
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,cz⟩ := g.1.1 c
  have xy := axis_sum_pair sym zero g ab ax by' cz
  obtain ⟨u,au⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) z
  have oy := diag_join single (neg _ _ ea ax) xy au
  have uy := single oy (axis_sum_left o f y)
  obtain ⟨d,ba⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp eb) a
  have dz := diag_join single ba (axis_sum_move sym au am_refl am_refl uy) (neg _ _ eb by')
  obtain ⟨_,m,ma,xo⟩ := dz
  obtain ⟨_,n,nb,yo⟩ := neg _ _ ec cz
  obtain ⟨v,va⟩ := n.toParallel.onto d
  have ov := single (x:=d) ⟨_,axis_slide_back m,xo,ma⟩ ⟨_,axis_slide_back n,yo,va⟩
  exact axis_sum_move sym ba am_refl am_refl (pmx_row sym (pmx_of n.toParallel) va nb (am_rev ov))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagRight
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- On the opposite side, moving f along the first axis adds one
    to the reading at every t contacting f. Normalize the testing
    point and conjugate the addition by the partner change. -/
theorem diag_right (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (whole : WholeReading Q e) (tf : Q t f) (pf : Q p f)
    (ea : Contact.A Q e a) (ap : AxisSum Q f o a f p)
    (wz : LocalStep Q e f w z) (m : RawRead Q e t a w) : Contact.Match Q t p e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have oe := step_unit ee zero sym slide.toParallel.total ((spin_quiet sym).mpr fe)
  rcases probe e t with ⟨l,el,tl⟩|miss
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee el (sym _ _ tl)
    have g := rb_shift_back (sc_swap sym pair)
    obtain ⟨s,ts⟩ := g.1.1 t
    have se := (g.2.2 ts h).mp tl
    obtain ⟨i,iw⟩ := g.2.1.2.1 w
    obtain ⟨j,je⟩ := g.2.1.2.1 e
    obtain ⟨k,kz⟩ := g.2.1.2.1 z
    have si := early_pair_first sym ee run comm g ts iw m
    have ia := raw_unique sym ee run si
      (raw_of_match sym ee run ea (early_unit_match sym ee whole se ea))
    have sj := early_pair_first sym ee run comm g ts je ((raw_contact sym ee whole t f).mp tf)
    have fj := (diag_read sym norm ee whole se sj.1).mp sj.2.1
    have we := diag_add r zero ee fe eq slide comm (.inl (fun _ => Iff.rfl)) m.1
      (show AxisSum Q f o e w z from ⟨_,slide,oe,wz⟩)
    have ik := axis_sum_pair sym zero (rb_shift_back (sc_swap sym g)) we iw je kz
    have ak := axis_sum_move sym ik ia am_refl am_refl
    obtain ⟨T,u,oa,fp⟩ := ap
    obtain ⟨b,jb⟩ := u.toParallel.total j
    have bk := diag_single r zero ee fe eq (show AxisSum Q f o a j b from ⟨T,u,oa,jb⟩) ak
    have pb := (frame_directional sym).mpr
      ((u.toParallel.compare (fun z => z e se) fp jb).mp ((frame_directional sym).mp fj))
    have ez := diag_axis r ee fe (lift_two_axes eq) m.1 wz
    have ek := frame_direction.mpr ((g.2.1.2.2 kz e).mpr (frame_direction.mp ez))
    have sk := (diag_read sym norm ee whole se ek).mpr
      (show Contact.Agree Q s p k from fun t st => (pb t st).trans (bk t))
    exact (early_pair_first sym ee run comm (rb_shift_back g) ts kz
      (raw_of_match sym ee run ek sk)).2.1
  have ft := echo_silent r zero ee ff fe probe (lift_two_axes eq) miss
  have mo : Contact.Match Q t a e o := by
    intro H G pair i j ti _
    exact ⟨fun h => (echo_quiet sym norm ee fe ea ((pair.1.2.2 ti f).mp ft) (sym _ _ h)).elim,
      fun h => (zero j (sym _ _ h)).elim⟩
  have wo := raw_unique sym ee run m (raw_of_match sym ee run
    (.inr (fun ⟨b,_,ob⟩ => zero b ob)) mo)
  have ze := echo_unique r (lift_two_axes eq) (step_input (fun t _ => wo t) (fun t _ => wo t) wz) oe
  have rt := ge_touch (frame_direction.mp ft) ff tf
  have tp := (rt p).mp (sym _ _ pf)
  exact fun _ _ h _ _ l i => (echo_hits sym norm tp ee _ _ h _ _ l i).trans (rw_column sym ze).symm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagNormalized
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every normalized perpendicular pair passes the entire
    comparison. Transpose the unit comparison to tie the two
    offsets together, then add one in the two opposite slots. -/
theorem diag_normalized (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (de : Q d e) (df : Q d f)
    (fj : Contact.A Q f j) (jj : Q j j) (ej : PathTurn Q f e e j)
    (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) :
    PathTurn Q f e p q := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  have whole := diag_whole r zero ee fe probe
  obtain ⟨a,ea,pa,ap⟩ := diag_translate r zero ee ff fe eq slide pf
  obtain ⟨b,fb,qb⟩ := echo_self sym norm zero ff (probe f q)
  have bq := diag_unit r zero ee fe de df fb qe qb
  have je := (incidence_match sym ee axis).mpr (ej.2 p q pf qe pq)
  have bj : Contact.Match Q b j e a := by
    have jq := (spin_agree sym (diag_reach sym norm jj)).mpr
      (show Contact.Agree Q j b q from fun i ji =>
        (qb i ((echo_line sym norm ff fj jj i).mpr ji)).symm)
    exact raw_chain (raw_transpose sym (raw_chain jq je))
      ((spin_agree sym (diag_reach sym norm ee)).mpr pa)
  refine ⟨pq,?_⟩
  intro t s tf se ts
  have js := (incidence_match sym ee axis).mpr (ej.2 t s tf se ts)
  have bs := diag_axial r ee ff comm fj jj ea fb bj js
  obtain ⟨w,read⟩ := ((raw_whole sym ee).mp whole).2 b s
  obtain ⟨z,wz⟩ := slide.toParallel.total w
  have left := diag_left r zero ee ff fe probe eq de df whole se bq wz read
  have ta := raw_of_match sym ee (echo_run sym norm ee fe) read.1
    (raw_chain (raw_flip bs) read.2.1)
  have right := diag_right r zero ee ff fe probe eq slide comm whole tf pf ea ap wz ta
  exact (incidence_match sym ee axis).mp (raw_chain left (raw_flip right))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagTurn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Transfers off both marks now use commutation proved separately.
    The case split is on the second reading. At a blank the
    comparison holds directly. -/
theorem diag_turn (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t)
    (x : X) : ∃ v, PathTurn Q f e x v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v :=
    fun {_ _ _ _} => diag_single r zero ee fe eq
  obtain ⟨j,fj,jj,_,ej⟩ := diag_first r zero ee ff fe probe eq slide single comm de df ce dc
  rcases probe f x with ⟨t,ft,xt⟩|miss
  · obtain ⟨_,_,g,h⟩ := echo_move sym norm ff ft (sym _ _ xt)
    obtain ⟨p,px⟩ := g.2.1.2.1 x
    have pf := ((sc_swap sym g).2.2 px h).mpr xt
    obtain ⟨q,qe,pq⟩ := diag_pencil r zero ee ff fe probe join eq slide pf
    have turn := diag_normalized r zero ee ff fe probe eq slide comm de df fj jj ej pf qe pq
    obtain ⟨v,vq⟩ := g.1.2.1 q
    exact ⟨v,diag_extend r ee comm (sc_swap sym g) px vq turn⟩
  have ex := (spin_axis sym ee (echo_run sym norm ee fe) eq
    ((spin_quiet sym).mpr fe)).mp ((spin_quiet sym).mpr miss)
  rcases diag_reach sym norm ee x ex with blank|⟨_,_,g,h⟩
  · exact ⟨x,(incidence_turn sym ee (normalize_axis sym norm ee)).mp (blank_self sym blank)⟩
  obtain ⟨v,vj⟩ := g.2.1.2.1 j
  exact ⟨v,diag_extend r ee comm g h vj ej⟩


/-- A single direction suffices for the old turn tests. -/
theorem diag_line (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (turn : ∀ x, Contact.A Q d x → ∃ v, PathTurn Q f e x v) :
    hs_pair_order Q ∧ ∀ x, ∃ v, PathTurn Q f e x v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨c,dc⟩ := turn d (.inl (fun _ => Iff.rfl))
  have ce := ((incidence_match sym ee (normalize_axis sym norm ee)).mpr
    (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr (sym _ _ df)
  have eq := diag_reflect r zero ee ff fe probe join both de df test ce dc.1
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc.1
  have slide := diag_slide r zero ee fe eq en no
  have comm : hs_pair_order Q := diag_order r zero ee ff fe probe join eq de df
    (fun _ => diag_pencil r zero ee ff fe probe join eq slide) turn
  exact ⟨comm,diag_turn r zero ee ff fe probe join eq slide comm de df ce dc.1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover both tests and their common marks without importing the
    solution. Swapping the two point paths is the only product test. -/
theorem diag_inputs (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have test := diag_tests r zero ee ff fe probe join both de df unit assoc
  have eq := diag_reflect r zero ee ff fe probe join both de df test ce dc
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  have slide := diag_slide r zero ee fe eq en no
  have comm : hs_pair_order Q := (diag_products r ee).mpr cycle
  refine ⟨sym,ee,norm,f,ff,?_,diag_agreement r zero ee ff fe probe join both de df test⟩
  intro x
  obtain ⟨u,xu⟩ := slide.toParallel.total x
  obtain ⟨v,xv⟩ := diag_turn r zero ee ff fe probe join eq slide comm de df ce dc x
  exact ⟨u,v,xu,xv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Without choosing a blank, a diagonal, a perpendicular or a
    motion, the static tests give two explicit alternatives. -/
theorem corner_cases (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ((∀ x y, Q x y → Q x x) ∧
      ∃ f o d, Q f f ∧ (∀ t, ¬ Q o t) ∧ ¬ Q e f ∧ Q d e ∧ Q d f ∧
      (∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d) ∧
      (∀ x y, Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f))) ∨
    ((∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) := by
  obtain ⟨r,ee,project,join,cycle,f,ff,fe,both,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨⟨o,zero⟩,probe⟩ := corner_search sym norm ee fe project
  obtain ⟨d,de,df⟩ := corner_joint sym norm ee ff fe join
  obtain ⟨unit,assoc⟩ := laws d de df
  rcases corner_alternative r zero ee ff fe probe join both de df assoc with
    ⟨loops,rows,table⟩|⟨_,c,ce,dc⟩
  · exact .inl ⟨loops,f,o,d,ff,zero,fe f (.inl (fun _ => Iff.rfl)),de,df,rows,table⟩
  exact .inr ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩


/-- It suffices to exclude universal self-contact on live rows.
    No witness of that failure is supplied. -/
theorem corner_inputs (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,miss,tests⟩ := h
  exact diag_inputs ((corner_cases ⟨r,ee,tests⟩).resolve_left (fun bad => miss bad.1))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceRecovery
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Return to the same tests on the same relation, even when no
    solution has been constructed. -/
theorem silence_recover (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,project,join,cycle,f,ff,fe,both,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym norm ee fe project
  have perp := silence_perp r zero ee ff fe probe both
  exact ⟨r,ee,project,join,cycle,f,fun x => (perp x).2,fun d de df =>
    ⟨silence_exact r zero ee fe probe join both de df (laws d de df).1,(laws d de df).2⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover both reading laws with the very same f at every
    joint point. The exception is excluded by an actual nonloop. -/
theorem exact_supply (h : Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    (∃ d t, Q d t ∧ ¬ Q d d) ∧
    ((∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) := by
  obtain ⟨ee,miss,read,equalize,law⟩ := h
  obtain ⟨r,comm,⟨o,zero⟩,project,join,polar,two,no⟩ :=
    exact_geometry ee ⟨miss,read,equalize⟩
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨f,s,fs,perp⟩ := polar e e ee
  have fe := (perp e).1.mp (.inl am_refl)
  have quiet (x : X) := (perp x).2.mp
  have off := echo_off sym p ee fe (.inl am_refl) (.inl am_refl) ee fs
  have both := two e e f ee off
  obtain ⟨d,ed,fd⟩ := join e f off
  have de := sym _ _ ed
  have df := sym _ _ fd
  have probe := (corner_search sym p ee fe project).2
  refine ⟨⟨d,e,de,no e d f ee de df (fe f (.inl am_refl))⟩,
    r,ee,project,join,(diag_products r ee).mp comm,f,perp,?_⟩
  intro k ke kf
  have consistent := law f k (quiet f (.inl am_refl)) ke kf
  exact ⟨exact_unit zero fe quiet consistent,
    exact_assoc r both ke kf (silence_total sym p zero ee fe probe join ke kf) consistent⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
