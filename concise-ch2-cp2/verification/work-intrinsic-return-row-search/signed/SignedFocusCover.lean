import SignedFocusPull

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

/-- If a ray misses the e column, every other column whose pole
    is off the e ray meets that ray. Choose a different live point v
    on the ray through the common contact z of e and x. This v lies
    on none of the three lines, so all three become contact columns
    at once. Disjointness of columns then reads as alignment. -/
theorem hs_focus_cover (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (quiet : sx_quiet Q f e) (x : X) :
    (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  rcases hs_focus_split s e x with along|off
  · exact .inr along
  have miss {a : X} (fa : Aligned Q f a) (ae : Q a e) : False := by
    obtain ⟨t,r,et⟩ := rw_hit s.1 (rw_line.mpr fa) (s.1 _ _ ae)
    exact quiet t r et
  obtain ⟨z,ez,xz⟩ := hs_focus_meet s off
  have nz : ¬ Origin Q z := fun h => h e (s.1 _ _ ez)
  obtain ⟨v,nv,zv,diff⟩ := hs_focus_rich s axial nz
  have fv : ¬ Aligned Q f v := fun h =>
    miss (hs_focus_join s nv h (total_aligned_flip zv)) (s.1 _ _ ez)
  obtain ⟨_,g,ov⟩ := hs_focus_hom s v
  obtain ⟨p,np,ray⟩ := hs_focus_ray s g ov fv
  obtain ⟨q,_,first⟩ := hs_focus_column s axial g ov (hs_focus_live s)
    (fun ve => diff (ge_touch zv (s.1 _ _ ez) ve))
  obtain ⟨r,_,last⟩ := hs_focus_column s axial g ov (k := x)
    (fun h => h z xz) (fun vx => diff (ge_touch zv (s.1 _ _ xz) vx))
  have pq : Aligned Q p q := by
    apply rw_align
    right
    rintro ⟨i,pi,qi⟩
    obtain ⟨a,ia⟩ := g.1 i
    exact miss ((ray ia).mp (s.1 _ _ pi)) ((first ia).mp (s.1 _ _ qi))
  obtain ⟨j,jz⟩ := g.2.1 z
  have qj := s.1 _ _ ((first jz).mpr (s.1 _ _ ez))
  have rj := s.1 _ _ ((last jz).mpr (s.1 _ _ xz))
  have pr : ¬ Aligned Q p r := by
    intro al
    have same := ge_touch (hs_focus_join s np (total_aligned_flip pq) al) qj rj
    apply off
    apply rw_line.mp
    left
    intro a
    obtain ⟨i,ia⟩ := g.2.1 a
    have test : Q a e ↔ Q a x :=
      (first ia).symm.trans ((rw_column s.1 same).trans (last ia))
    exact ⟨fun h => s.1 _ _ (test.mp (s.1 _ _ h)),
      fun h => s.1 _ _ (test.mpr (s.1 _ _ h))⟩
  obtain ⟨t,pt,rt⟩ := hs_focus_meet s pr
  obtain ⟨a,ta⟩ := g.1 t
  exact .inl (rw_hit s.1 (rw_line.mpr ((ray ta).mp (s.1 _ _ pt)))
    (s.1 _ _ ((last ta).mp (s.1 _ _ rt))))

/-- Bring the empty reading onto the reference axis. Then move
    its probe direction onto the axis and take the preimage of e.
    This produces both the second reference and the symmetry. -/
theorem hs_focus_second (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y) :
    ∃ f R, Bridge Q Q R ∧ R f e ∧ sx_quiet Q f e ∧ ¬ Aligned Q e f := by
  obtain ⟨x,p,nx,np,xp⟩ := hs_focus_empty s axial
  obtain ⟨_,_,_,a,d,pa,h,ea⟩ := hs_focus_path s np
  obtain ⟨b,xb⟩ := d.left x
  have nb : ¬ Origin Q b := fun z => nx ((d.origin xb).mpr z)
  have be := oc_quiet s.1 (rb_shift_back h) ea (rr_quiet d xb pa xp)
  obtain ⟨c,R,g,bc,ec⟩ := hs_focus_turn s b
  obtain ⟨f,fe⟩ := g.right e
  have nf : ¬ Origin Q f := fun z => hs_focus_live s ((g.origin fe).mp z)
  have fb := (ir_aligned g fe bc).mpr ec
  obtain ⟨_,_,m,bf⟩ := hs_focus_orbit s nb nf (total_aligned_flip fb)
  have low := hs_col_equal be (show sx_quiet Q b o from fun t _ => s.2.1 t)
  have eq := rsl_read s.1 m bf low
  have quiet : sx_quiet Q f e := fun t r q => s.2.1 t ((eq t r).mp q)
  refine ⟨f,R,g,fe,quiet,?_⟩
  intro ef
  obtain ⟨a,ea',hit⟩ := hs_focus_axial s axial (hs_focus_live s)
  have fa := hs_focus_join s (hs_focus_live s) (total_aligned_flip ef) ea'
  obtain ⟨u,ru,eu⟩ := rw_hit s.1 (rw_line.mpr fa) hit
  exact quiet u ru eu

theorem hs_focus_plane (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y) :
    ∃ f R, hs_local_plane Q e o f R := by
  obtain ⟨f,R,d,fe,quiet,off⟩ := hs_focus_second s axial
  exact ⟨f,R,s.1,s.2.1,⟨d,quiet⟩,fe,off,hs_focus_cover s axial quiet,s.2.2.2.1,s.2.2.1⟩

#print axioms hs_focus_cover
#print axioms hs_focus_second
#print axioms hs_focus_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
