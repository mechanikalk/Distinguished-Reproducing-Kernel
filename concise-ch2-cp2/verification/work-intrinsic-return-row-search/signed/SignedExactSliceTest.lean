import SignedExactSlice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

variable {Z : Prop}

/-- The order comparison descends even for new movements defined
    only on the smaller carrier. Literal equality of the two answers
    is stable here because they are both on the reference line. -/
theorem hs_exact_slice_order (s : hs_focus Q e o) (h : hs_exact_exchange Q e o)
    (nn : ¬ ¬ Z) {a b : {x // Aligned Q e x ∨ Z}} (ea : a.val=e) (ob : b.val=o) :
    let R := hs_exact_slice Q e Z
    ∀ H J A B, pmv_pair R H J → pmv_pair R A B → ∀ x u y v z, (x=a ∨ x=b) →
      H x u → A u y → A x v → H v z → z=y := by
  intro R H J A B m n x u y v z start xu uy xv vz
  obtain ⟨_,zero,_,_,_,root,swap,_⟩ := hs_exact_exchange_parts.mp h
  have pin : DistinctAxis Q e := (hs_exact_exchange_joint zero root swap).1
  have orig : x.val=e ∨ x.val=o :=
    start.imp (fun eq => (congrArg Subtype.val eq).trans ea)
      (fun eq => (congrArg Subtype.val eq).trans ob)
  have ex : Aligned Q e x.val :=
    orig.elim (fun xe => xe.symm ▸ am_unit) (fun xo => xo.symm ▸ hs_axis_zero zero e)
  have line := hs_exact_slice_line s nn
  have ay : Aligned Q e y.val := by
    have ax := (line a x).mpr (ea.symm ▸ ex)
    have al := (line a y).mp ((n.1.2.2 uy a).mp ((m.1.2.2 xu a).mp ax))
    exact Eq.mp (congrArg (fun t => Aligned Q t y.val) ea) al
  apply Subtype.ext
  apply pin (rw_exact pin ay)
  apply (hs_focus_decide s z.val y.val).resolve_right
  intro diff
  apply nn
  intro yes
  have d := hs_exact_slice_full (Q := Q) (e := e) yes
  have eq := swap _ _ _ _ (rw_pair d m) (rw_pair d n) x.val u.val y.val v.val z.val orig
    ⟨x,u,rfl,rfl,xu⟩ ⟨u,y,rfl,rfl,uy⟩ ⟨x,v,rfl,rfl,xv⟩ ⟨v,z,rfl,rfl,vz⟩
  exact diff (eq.symm ▸ (am_refl (Q := Q) (x := y.val)))

/-- The restricted state still satisfies all tests except the one
    asking for an actual outside point. For triple symmetry, choose
    a motion that exchanges the blank and reference. -/
theorem hs_exact_slice_local (h : hs_exact_exchange Q e o) (nn : ¬ ¬ Z) :
    ∃ a b, hs_exact_local (hs_exact_slice Q e Z) a b ∧ a.val=e ∧ b.val=o := by
  obtain ⟨sym,zero,ax,⟨p,off⟩,turn,root,swap,G,g,oe⟩ := hs_exact_exchange_parts.mp h
  obtain ⟨pin,joint⟩ := hs_exact_exchange_joint zero root swap
  have s : hs_focus Q e o :=
    ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,turn,G,e,p,g,oe,off⟩
  let Y := {x // Aligned Q e x ∨ Z}
  let a : Y := ⟨e,.inl am_unit⟩
  let b : Y := ⟨o,.inl (hs_axis_zero zero e)⟩
  have line := hs_exact_slice_line s nn
  obtain ⟨t,et,hit⟩ := hs_focus_axial s ax (hs_focus_live s)
  refine ⟨a,b,⟨fun x y => sym x.val y.val,fun y => zero y.val,
    ⟨a,⟨t,.inl et⟩,(line a _).mpr et,hit⟩,?_,?_,
    hs_exact_slice_order (a := a) (b := b) s h nn rfl rfl,?_⟩,rfl,rfl⟩
  · intro x xe
    rcases x.property with ex|yes
    · exact ⟨x,Eq,⟨fun u => ⟨u,rfl⟩,fun v => ⟨v,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,(line a x).mpr ex⟩
    obtain ⟨c,V,d,xc,ec⟩ := turn x.val xe
    have j := hs_exact_slice_full (Q := Q) (e := e) yes
    let y : Y := ⟨c,.inl ec⟩
    exact ⟨y,_,rw_bridge j.flip d,⟨x.val,c,rfl,rfl,xc⟩,(line a y).mpr ec⟩
  · intro x ex
    rcases root x.val ((line a x).mp ex) with blank|⟨H,J,u,m,eu,ux⟩
    · exact .inl (fun y => blank y.val)
    let v : Y := ⟨u,.inl ((m.1.2.2 eu e).mp am_unit)⟩
    exact .inr ⟨_,_,v,⟨hs_exact_slice_motion s nn m.1,hs_exact_slice_motion s nn m.2.1,
      fun hi jk => m.2.2 hi jk⟩,eu,ux⟩
  obtain ⟨T,act,ot,dir⟩ := hs_exact_slice_flip s pin g oe
  obtain ⟨l,r⟩ := hs_exact_slice_total Z act.1 act.2.1 dir
  have col := hs_exact_slice_col s nn
  refine ⟨fun i j => T i.val j.val,⟨l,r,?_⟩,ot⟩
  intro i j k u v w iu jv kw
  exact (col i j k).trans ((act.2.2 iu jv kw).trans (col u v w).symm)

/-- Even if the recovered reference may change, the named datum on
    the restricted state has exactly the strength of the proposition. -/
theorem hs_exact_slice_iff (h : hs_exact_exchange Q e o) (nn : ¬ ¬ Z) :
    Concise.ContactInput.datum (hs_exact_slice Q e Z) ↔ Z := by
  obtain ⟨sym,zero,_,⟨p,off⟩,turn,root,swap,G,g,oe⟩ := hs_exact_exchange_parts.mp h
  have joint := (hs_exact_exchange_joint zero root swap).2
  have s : hs_focus Q e o :=
    ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,turn,G,e,p,g,oe,off⟩
  have line := hs_exact_slice_line s nn
  apply hs_exact_exchange_datum.trans
  constructor
  · rintro ⟨a,b,ab⟩
    obtain ⟨c,miss⟩ := (hs_exact_local_iff.mp ab).2
    rcases a.property with ea|z
    · rcases c.property with ec|z
      · exact (miss ((line a c).mpr
          (hs_focus_join s (hs_focus_live s) (total_aligned_flip ea) ec))).elim
      exact z
    exact z
  intro z
  obtain ⟨a,b,test,ea,_⟩ := hs_exact_slice_local h nn
  refine ⟨a,b,hs_exact_local_iff.mpr ⟨test,⟨p,.inr z⟩,?_⟩⟩
  intro al
  exact off (ea ▸ (line a ⟨p,.inr z⟩).mp al)

#print axioms hs_exact_slice_order
#print axioms hs_exact_slice_local
#print axioms hs_exact_slice_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
