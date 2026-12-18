import RHPlaneFrame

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

variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- Changing perpendicular frames preserves the pairing of any two
    linear combinations, including when either combination vanishes. -/
theorem frame_pair (w : rw_marked Q e o f M D P)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n i j)
    (sx : FrameSum Q e o u v a b x) (ty : FrameSum Q e o i j a b y)
    (sp : FrameSum Q e o u v c d p) (tq : FrameSum Q e o i j c d q)
    (xp : ap_value Q e o x p r) : ap_value Q e o y q r := by
  obtain ⟨_,_,au,bv,pq⟩ := sx
  obtain ⟨m,an',_⟩ := am_total w (ad_axis w au) n
  obtain ⟨k,bn,_⟩ := am_total w (ad_axis w bv) n
  obtain ⟨xu,xv⟩ := frame_sum_read w s ⟨_,_,au,bv,pq⟩ an' bn
  obtain ⟨yi,yj⟩ := frame_sum_read w t ty an' bn
  obtain ⟨_,_,cu,dv,ss⟩ := sp
  obtain ⟨_,_,ci,dj,tt⟩ := tq
  obtain ⟨l,_,cl,_⟩ := am_star_total w (ad_axis w cu)
  obtain ⟨h,_,dh,_⟩ := am_star_total w (ad_axis w dv)
  obtain ⟨z,ml,_⟩ := am_total w xu.1 l
  obtain ⟨g,kh,_⟩ := am_total w xv.1 h
  obtain ⟨_,zg⟩ := (an_group w).reversible.toProbeSum.total z g
  have old := ah_add_right w (ah_right w xu cl cu ml) (ah_right w xv dh dv kh) ss zg
  have new := ah_add_right w (ah_right w yi cl ci ml) (ah_right w yj dh dj kh) tt zg
  exact ap_compat w new am_refl am_refl (ap_unique w old xp)

/-- Every pair of frames of equal squared length determines an action.
    Onto and the partner law follow from preservation of all pairings. -/
theorem frame_action (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n i j) :
    ∃ R, TableAction K R ∧ TableAction L R ∧ R u i ∧ R v j := by
  let F := fun x y => ∃ a b, FrameSum Q e o u v a b x ∧ FrameSum Q e o i j a b y
  have total (x : X) : ∃ y, F x y := by
    obtain ⟨a,b,h⟩ := frame_expansion w s x
    obtain ⟨_,_,au,bv,pq⟩ := h
    obtain ⟨y,h'⟩ := frame_sum_total w (ad_axis w au) (ad_axis w bv) i j
    exact ⟨y,a,b,⟨_,_,au,bv,pq⟩,h'⟩
  have names {x y z : X} (xy : F x y) (yz : SameRow Q y z) : F x z := by
    obtain ⟨a,b,old,p,q,ai,bj,pq⟩ := xy
    exact ⟨a,b,old,p,q,ai,bj,(ag_rows w am_refl am_refl yz).mp pq⟩
  have keep : ∀ {x p y q r}, F x y → F p q → ap_value Q e o x p r → ap_value Q e o y q r := by
    rintro x p y q r ⟨_,_,sx,ty⟩ ⟨_,_,sp,tq⟩
    exact frame_pair w s t sx ty sp tq
  have act := hs_pair_to_action w k' l' total names keep
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨F,act,(hs_same_group sol F).2.mp act,
    ⟨e,o,⟨u,o,am_one_left,am_zero_left,(zero u).2⟩,i,o,am_one_left,am_zero_left,(zero i).2⟩,
    ⟨o,e,⟨o,v,am_zero_left,am_one_left,(zero v).1⟩,o,j,am_zero_left,am_one_left,(zero j).1⟩⟩

/-- Two actions agreeing on a frame agree on all names of all points. -/
theorem frame_action_unique (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (t : PlaneFrame Q e o n i j)
    (r : TableAction K R) (s : TableAction K S) (ru : R u i) (rv : R v j)
    (su : S u i) (sv : S v j) : Equivalent R S := by
  obtain ⟨a,_⟩ := hs_action_linear w k' l' r
  obtain ⟨b,_⟩ := hs_action_linear w k' l' s
  have eq {x p q : X} (xp : R x p) (xq : S x q) : SameRow Q p q := by
    obtain ⟨_,xu,_⟩ := ap_total w x u
    obtain ⟨_,xv,_⟩ := ap_total w x v
    exact frame_separates w t (a xp ru xu) (b xq su xu) (a xp rv xv) (b xq sv xv)
  intro x y
  constructor
  · intro h
    obtain ⟨z,xz⟩ := s.total x
    exact s.respects am_refl ((hs_point_rows w k' l' z y).2.mp (am_rev (eq h xz))) xz
  intro h
  obtain ⟨z,xz⟩ := r.total x
  exact r.respects am_refl ((hs_point_rows w k' l' z y).2.mp (eq xz h)) xz

#print axioms frame_pair
#print axioms frame_action
#print axioms frame_action_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
