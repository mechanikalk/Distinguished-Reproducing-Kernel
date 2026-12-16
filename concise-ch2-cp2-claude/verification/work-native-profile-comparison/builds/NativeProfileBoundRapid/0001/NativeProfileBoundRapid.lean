import NativeProfileBoundPath

/-! A synchronized drawing consists only of rapid finite samples
satisfying the path equations, with the two input limits specified.
Completion provides all intermediate limits. Applying the graph
tests then gives the limiting denominator and its inverse. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Inverse Conjugate)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i u v z : X}

def Sample (Q : X → X → Prop) (e f u v w l r a b j z y : X) :=
  Times Q e f u v w ∧ Conjugate Q e f u l ∧ Conjugate Q e f w r ∧
  Times Q e f l u a ∧ Times Q e f r w b ∧
  Plus Q e f a b j ∧ Plus Q e f e j z ∧ Inverse Q e f z y

def RapidPath (Q : X → X → Prop) (e f i u v : X) :=
  ∃ U V W L R A B J Z Y : Nat → X,
    PointRapidTo Q e f i U u ∧ PointRapidTo Q e f i V v ∧
    PointRapid Q e f i W ∧ PointRapid Q e f i L ∧ PointRapid Q e f i R ∧
    PointRapid Q e f i A ∧ PointRapid Q e f i B ∧ PointRapid Q e f i J ∧
    PointRapid Q e f i Z ∧ PointRapid Q e f i Y ∧
    ∀ n, Sample Q e f (U n) (V n) (W n) (L n) (R n) (A n) (B n) (J n) (Z n) (Y n)

theorem rapid_unit (h : Three Q e f i) : PointRapidTo Q e f i (fun _ => e) e := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have oe := p.commute ho (p.plus_zero (.inl rfl) ho)
  have one : NativeIncidencePlane.Numeral Q e f 1 e := ⟨o,ho,oe⟩
  have den : IntegerTerm.Draw Q e f (.add (.nat 0) .one) e := ⟨o,ho,e,rfl,oe⟩
  have et := p.times_one r (.inl rfl)
  have ot := p.times_one r (zero_axis ho)
  have enc : PointEncoded Q e f i ⟨1,0,0⟩ e :=
    ⟨.one,⟨⟨e,⟨e,one,e,rfl,et⟩,e,rfl,e,den,et⟩,
      ⟨o,⟨o,ho,e,rfl,ot⟩,o,ho,e,den,ot⟩⟩,rfl⟩
  exact ⟨⟨fun _ => ⟨1,0,0⟩,fun _ => enc,fun n _ _ _ _ => h.self_near _ n⟩,
    fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩

/-- Every index has the required witnesses independently, including a
bounded reciprocal. This lemma does not select a sequence of witnesses. -/
theorem sample_at (h : Three Q e f i) {U V : Nat → X}
    (hu : PointRapid Q e f i U) (hv : PointRapid Q e f i V) (n : Nat) :
    ∃ w l r a b j z y, Sample Q e f (U n) (V n) w l r a b j z y ∧
      PositiveRatio Q e f z ∧ Certificate Q e f i z y := by
  obtain ⟨_,_,⟨_,_,_,_,m,⟨_,cu,nu⟩,⟨_,cw,nw⟩,sum,total⟩,pos,cert⟩ :=
    rapid_bound h hu hv n
  exact ⟨_,_,_,_,_,_,_,_,⟨m,cu,cw,nu,nw,sum,total,cert.1⟩,pos,cert⟩

theorem rapid_path_limits (h : Three Q e f i) (g : RapidPath Q e f i u v) :
    ∃ z y, PathSum Q e f u v z ∧ PointReached Q e f i z ∧
      PointReached Q e f i y ∧ Inverse Q e f z y := by
  obtain ⟨U,V,W,L,R,A,B,J,Z,Y,hu,hv,hw,hl,hr,ha,hb,hj,hz,hy,step⟩ := g
  have test := h.point.limits
  have finish {T : Nat → X} (ht : PointRapid Q e f i T) :
      ∃ t, PointRapidTo Q e f i T t := by
    obtain ⟨_,endp⟩ := test.finish ht
    exact ⟨_,ht,endp⟩
  obtain ⟨w,tw⟩ := finish hw
  obtain ⟨l,tl⟩ := finish hl
  obtain ⟨r,tr⟩ := finish hr
  obtain ⟨a,ta⟩ := finish ha
  obtain ⟨b,tb⟩ := finish hb
  obtain ⟨j,tj⟩ := finish hj
  obtain ⟨z,tz⟩ := finish hz
  obtain ⟨y,ty⟩ := finish hy
  have unit := rapid_unit h
  have mul := test.times hu hv tw (fun n => (step n).1)
  have cu := test.conjugate hu tl (fun n => (step n).2.1)
  have cw := test.conjugate tw tr (fun n => (step n).2.2.1)
  have nu := test.times tl hu ta (fun n => (step n).2.2.2.1)
  have nw := test.times tr tw tb (fun n => (step n).2.2.2.2.1)
  have sum := test.plus ta tb tj (fun n => (step n).2.2.2.2.2.1)
  have total := test.plus unit tj tz (fun n => (step n).2.2.2.2.2.2.1)
  have inv := test.times tz ty unit (fun n => (step n).2.2.2.2.2.2.2)
  exact ⟨z,y,⟨w,a,b,j,mul,⟨l,cu,nu⟩,⟨r,cw,nw⟩,sum,total⟩,⟨Z,tz⟩,⟨Y,ty⟩,inv⟩

theorem rapid_path_inverse (h : Three Q e f i) (rapid : RapidPath Q e f i u v)
    (g : PathSum Q e f u v z) :
    ∃ y, PointReached Q e f i y ∧ Inverse Q e f z y ∧ Inverse Q e f y z := by
  obtain ⟨_,_,k,_,hit,inv⟩ := rapid_path_limits h rapid
  obtain rfl := path_single h g k
  exact ⟨_,hit,inv,h.drawing_comm inv⟩

theorem rapid_path_nonzero (h : Three Q e f i) (rapid : RapidPath Q e f i u v)
    (g : PathSum Q e f u v z) : ¬ Origin Q z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,inv,_⟩ := rapid_path_inverse h rapid g
  exact (p.factors_nonzero r s inv (p.unit_from_reflection r)).1

#print axioms Sample
#print axioms RapidPath
#print axioms rapid_unit
#print axioms sample_at
#print axioms rapid_path_limits
#print axioms rapid_path_inverse
#print axioms rapid_path_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile
