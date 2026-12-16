import SignedShiftBack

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

/-- Conjugate the candidate by a paired motion carrying e to a
    predecessor of the blank. Following by the candidate itself
    fixes the blank, preserves the f reading and stays on each line. -/
theorem hs_shift_round (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y)
    (h : sc_pair Q H G) (eg : H e a) (go : hs_shift_point Q e o f a o) (x : X) :
    ∃ i j u y, H i x ∧ hs_shift_point Q e o f i j ∧ H j u ∧
      hs_shift_point Q e o f u y ∧ Same Q f x y ∧ Aligned Q x y := by
  obtain ⟨i,ix⟩ := h.1.2.1 x
  obtain ⟨j,ij⟩ := all i
  obtain ⟨u,ju⟩ := h.1.1 j
  obtain ⟨y,uy⟩ := all u
  have p := hs_shift_parallel s h
  have xu := (p.compare (hs_shift_marks s).2.1 ix ju).mp ij.1.1
  refine ⟨i,j,u,y,ix,ij,ju,uy,link xu uy.1.1,hs_shift_radial s ?_⟩
  intro k nk xo
  obtain ⟨b,ob⟩ := h.1.1 o
  have row := hs_shift_blank s.2.1 ((sc_origin h ob).mp s.2.1)
  have oi := (p.compare nk ob ix).mpr (fun t r => (row t).symm.trans (xo t r).symm)
  have gu := (p.compare nk eg ju).mp (ij.1.2 k nk oi)
  exact flip (hs_shift_forward s all nk go uy gu)

theorem hs_shift_pinned (s : hs_local_plane Q e o f R)
    (off : ¬ Aligned Q e x) (same : Same Q f x y) (xy : Aligned Q x y) : SameRow Q x y := by
  obtain ⟨t,r,xt⟩ := (s.2.2.2.2.2.1 x).resolve_right off
  exact ge_touch xy xt ((same t r).mp xt)

/-- A round trip fixes every transverse row. A transverse anchor
    then determines every axial row. The initial existence test
    has no reverse quantifier. -/
theorem hs_shift_onto (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) (x : X) :
    ∃ u, hs_shift_point Q e o f u x := by
  obtain ⟨g,eg,ng,go⟩ := hs_shift_preimage s all
  obtain ⟨H,G,h,step⟩ := (hs_shift_axis s eg).resolve_left ng
  obtain ⟨i,j,u,y,ix,ij,ju,uy,xf,xy⟩ := hs_shift_round s all h step go x
  refine ⟨u,hs_shift_close uy ?_⟩
  rcases hs_shift_cases s x with off|ex
  · exact fun t => (hs_shift_pinned s off xf xy t).symm
  obtain ⟨a,fa⟩ := all f
  obtain ⟨v,off,xv⟩ := hs_shift_anchor s fa.1 ex
  obtain ⟨b,c,d,w,bv,bc,cd,dw,vf,vw⟩ := hs_shift_round s all h step go v
  have row := hs_shift_pinned s off vf vw
  have ne := (hs_shift_marks s).1
  have p := hs_shift_parallel s h
  have ib := (p.compare ne ix bv).mpr xv
  have jc := hs_shift_forward s all ne ij bc ib
  have ud := (p.compare ne ju cd).mp jc
  have yw := hs_shift_forward s all ne uy dw ud
  exact hs_shift_pin s ne (hs_shift_axial s) ((hs_shift_track s xf).mp ex) ex
    (fun t r => (yw t r).trans ((row t).symm.trans (xv t r).symm))

/-- The pointwise existence test produces the motion itself.
    Totality is the only clause to check for this explicit relation. -/
theorem hs_shift_generated (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) :
    Slide Q f (hs_shift_point Q e o f) ∧ hs_shift_point Q e o f o e := by
  have p : pmx_map Q (hs_shift_point Q e o f) :=
    ⟨all,hs_shift_onto s all,fun nk xy ab => hs_shift_forward s all nk xy ab⟩
  exact ⟨⟨hs_shift_reflect s p (hs_shift_start s) p,fun xy => xy.1.1⟩,hs_shift_start s⟩

theorem hs_shift_total (s : hs_local_plane Q e o f R) :
    (∀ x, ∃ y, hs_shift_point Q e o f x y) ↔
      ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y := by
  constructor
  · intro all
    obtain ⟨m,oe⟩ := hs_shift_generated s all
    exact ⟨_,o,e,pmx_of m.toParallel,s.2.1,oe,(hs_shift_marks s).1⟩
  intro move x
  obtain ⟨N,m,oe⟩ := hs_shift_construct s move
  obtain ⟨y,xy⟩ := m.toParallel.total x
  exact ⟨y,hs_shift_fits s m oe xy⟩

/-- Every allowed slide has exactly the output rows prescribed
    by the point test, including when a row has several names. -/
theorem hs_shift_exact (s : hs_local_plane Q e o f R) (m : Slide Q f N)
    (oe : N o e) (xy : N x y) : hs_shift_point Q e o f x z ↔ SameRow Q y z := by
  have fit := hs_shift_fits s m oe xy
  constructor
  · intro xz
    have all : ∀ a, ∃ b, hs_shift_point Q e o f a b := by
      intro a
      obtain ⟨b,ab⟩ := m.toParallel.total a
      exact ⟨b,hs_shift_fits s m oe ab⟩
    exact hs_shift_rows s (fun _ nk => hs_shift_forward s all nk fit xz (fun _ _ => Iff.rfl))
  exact hs_shift_close fit

/-- Both composites of the constructed relation with its converse
    are precisely equality of rows. This includes every name in a row. -/
theorem hs_shift_laws (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) :
    let F := hs_shift_point Q e o f
    ∀ x y, (Chain F (Reverse F) x y ↔ SameRow Q x y) ∧
      (Chain (Reverse F) F x y ↔ SameRow Q x y) := by
  intro F x y
  obtain ⟨m,oe⟩ := hs_shift_generated s all
  have p := pmx_of m.toParallel
  obtain ⟨_,rows⟩ := hs_shift_reverse s p oe p
  constructor
  · constructor
    · rintro ⟨z,xz,yz⟩
      exact (rows xz yz).mpr (fun _ => Iff.rfl)
    intro xy
    obtain ⟨z,xz⟩ := all x
    obtain ⟨u,yu⟩ := all y
    exact ⟨z,xz,hs_shift_close yu ((rows yu xz).mp (fun t => (xy t).symm))⟩
  constructor
  · rintro ⟨z,zx,zy⟩
    exact (rows zx zy).mp (fun _ => Iff.rfl)
  intro xy
  obtain ⟨z,zx⟩ := m.toParallel.onto x
  exact ⟨z,zx,hs_shift_close zx xy⟩

#print axioms hs_shift_round
#print axioms hs_shift_pinned
#print axioms hs_shift_onto
#print axioms hs_shift_generated
#print axioms hs_shift_total
#print axioms hs_shift_exact
#print axioms hs_shift_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
