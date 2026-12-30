import AbcMirrorImage
import AbcMirrorEven
import AbcMirrorOdd

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {K : X}

/-- If a is even, use a and b themselves as the two parameters.
    The first leg is c times their gap and the other is 2ab. -/
theorem abc_mirror_even (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (two : IntrinsicSum Q e e d) (even : CountDvd Q e o d a) :
    ∃ K s, AbcMirrorImage Q e o a b c r K s := by
  have ha := point.1
  have hb := point.2.1
  have hc := (abc_positive w point).1
  obtain ⟨i,hi,aa⟩ := cd_mul w ha ha
  obtain ⟨j,hj,bb⟩ := cd_mul w hb hb
  obtain ⟨C,_,cc⟩ := cd_mul w hc hc
  obtain ⟨z,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have hz := count_add w hi hj ij
  obtain ⟨K,_,zz⟩ := cd_mul w hz hz
  obtain ⟨h,y,A,B,m,s,u,t,hh,hy,gap,ay,hyu,ab,tri,out,v,dt,legs⟩ :=
    abc_mirror_pair w two ha point.2.2.1 hb point.2.2.2.1 point.2.2.2.2.1 even aa bb ij zz
  have yc := (an_group w).single ay point.2.2.2.2.2.1
  have ch := am_move w (aq_comm w hyu (cd_axis w hy)) yc am_refl am_refl
  obtain ⟨uz,zC,low⟩ := abc_mirror_even_size w point aa bb ij cc hh gap ch
  have form : AbcMirrorForm Q e o a b u v := by
    refine ⟨d,t,i,j,two,ab,aa,bb,.inl ⟨.inl even,dt,?_⟩⟩
    rcases gap with ah|bh
    · exact .inl (abc_square_difference w ha hb ah ay aa bb hyu)
    exact .inr (abc_square_difference w hb ha bh (an_swap w ay) bb aa hyu)
  refine ⟨K,s,abc_mirror_image w point tri out legs form hh ch ?_ cc uz zC low⟩
  intro p hp
  have pass := abc_mirror_factors w ha hb ab hp
  have dbl := abc_mirror_factors w (rc_succ (count_one w) two) (count_mul w ha hb ab) dt hp
  constructor
  · intro pv
    rcases dbl.mp pv with pd|pt
    · exact .inl (cd_trans w pd even)
    exact pass.mp pt
  exact fun hit => dbl.mpr (.inr (pass.mpr hit))

/-- For two odd summands use the half gap x and the half sum y.
    The legs are now ab and cx. No factor of two is lost. -/
theorem abc_mirror_halves (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (oa : ¬ CountDvd Q e o d a) (ob : ¬ CountDvd Q e o d b)
    (lt : Smaller Q e o a b) : ∃ K s, AbcMirrorImage Q e o a b c r K s := by
  obtain ⟨x,y,m,s,half,xy,dy,h,dx,ah⟩ := abc_mirror_odd w point two oa ob lt
  obtain ⟨A,B,K,N,S,lift⟩ := abc_right_lift w half two oa
  have tri : AbcTriHeight Q e o K S := ⟨x,a,y,m,s,d,A,B,N,half,two,oa,lift⟩
  obtain ⟨l,v,u,z,i,j,t,_,_,_,_,_,xl,al,xt,dt,xx,yy,ij,legs,out,_⟩ := lift
  obtain ⟨hv,hu,hz,vv,uu,zz⟩ := legs
  have hx := half.1
  have hy := (abc_positive w half).1
  have hc := (abc_positive w point).1
  have ab := am_move w al am_refl ((an_group w).single xl xy) am_refl
  have cx := am_compose w dy (aq_comm w xt (cd_axis w hy)) dt
  obtain ⟨C,_,cc⟩ := cd_mul w hc hc
  obtain ⟨uz,zC,_⟩ := abc_mirror_odd_size w point two half xy dy xx yy ij cc cx
  obtain ⟨p,_,aa⟩ := cd_mul w point.1 point.1
  obtain ⟨q,_,bb⟩ := cd_mul w point.2.1 point.2.1
  obtain ⟨g,dbl⟩ := (an_group w).reversible.toProbeSum.total u u
  have dg := (ri_double w two).mpr dbl
  have hc' := am_compose w dx (aq_comm w cx (cd_axis w hx)) dg
  have form : AbcMirrorForm Q e o a b u v :=
    ⟨d,v,p,q,two,ab,aa,bb,.inr ⟨oa,ob,am_refl,g,dbl,
      .inl (abc_square_difference w point.1 point.2.1 ah point.2.2.2.2.2.1 aa bb hc')⟩⟩
  exact ⟨K,S,abc_mirror_image w point tri (abc_point_swap w out) ⟨hu,hv,hz,uu,vv,zz⟩ form hx cx
    (fun _ hp => abc_mirror_factors w point.1 point.2.1 ab hp) cc uz zC
    ⟨y,hy,⟨j,yy,i,count_mul w hx hx xx,an_swap w ij⟩,c,(ri_double w two).mp dy,abc_within_self w c⟩⟩

theorem abc_mirror_swap (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b)
    (image : AbcMirrorImage Q e o a b c r K s) : AbcMirrorImage Q e o b a c r K s := by
  obtain ⟨tri,z,h,u,H,W,C,T,F,hz,hh,ch,uz,zz,rh,Hz,rad,cc,zC,zT,TF,CF,v,i,j,m,out,legs,form⟩ := image
  exact ⟨tri,z,h,u,H,W,C,T,F,hz,hh,ch,uz,zz,rh,Hz,rad,cc,zC,zT,TF,CF,v,i,j,m,out,legs,
    abc_mirror_form_swap w hb form⟩

theorem abc_mirror_construct (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (ne : ¬ SameRow Q a b) :
    ∃ K s, AbcMirrorImage Q e o a b c r K s := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  rcases cd_decide w hd point.1 with da|oa
  · exact abc_mirror_even w point two da
  rcases cd_decide w hd point.2.1 with db|ob
  · obtain ⟨K,s,image⟩ := abc_mirror_even w (abc_point_swap w point) two db
    exact ⟨K,s,abc_mirror_swap w point.1 image⟩
  rcases abc_order w point.1 point.2.1 with ab|ba
  · have lt := (abc_order w point.2.1 point.1).resolve_left
      (fun ba => ne (count_bound_antisymm w ab ba))
    exact abc_mirror_halves w point two oa ob lt
  obtain ⟨K,s,image⟩ := abc_mirror_halves w (abc_point_swap w point) two ob oa ba
  exact ⟨K,s,abc_mirror_swap w point.1 image⟩

#print axioms abc_mirror_even
#print axioms abc_mirror_halves
#print axioms abc_mirror_swap
#print axioms abc_mirror_construct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
