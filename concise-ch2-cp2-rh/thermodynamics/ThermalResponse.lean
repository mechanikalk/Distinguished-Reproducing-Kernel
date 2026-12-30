import ThermalPrediction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- For each count pair in the positive range, all measured
    shifts and the two formulas for U use the same coefficients. -/
theorem thermal_response (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ T Y B Z x W E N U, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
      (∃ t, IntrinsicSum Q T T t ∧ ro_less Q e o t e) ∧
      ModeReading Q e o K L a b Y B Z ∧
      (∀ y b' z, ModeReading Q e o K L a b y b' z ↔
        SameRow Q y Y ∧ SameRow Q b' B ∧ SameRow Q z Z) ∧
      ro_positive Q e o Y ∧ ro_positive Q e o B ∧ ro_positive Q e o Z ∧
      am_mul Q e o Y B Z ∧ IntrinsicSum Q Z B Y ∧
      ro_positive Q e o x ∧ ro_positive Q e o W ∧ ChannelPair Q e o r s T Y B x W U ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o x W N ∧ am_mul Q e o T E U ∧
      ro_positive Q e o E ∧ ro_positive Q e o N ∧ ro_positive Q e o U ∧
      (∃ t z, IntrinsicSum Q Y B t ∧ am_mul Q e o r U z ∧ am_mul Q e o s t z) ∧
      (∃ j k l m p, am_mul Q e o T T j ∧ am_mul Q e o r r k ∧ am_mul Q e o s s l ∧
          am_mul Q e o j N m ∧ am_mul Q e o k m p ∧ am_mul Q e o l Z p) ∧
      ∃ g h t, am_mul Q e o s r g ∧ am_mul Q e o g Z h ∧
        IntrinsicSum Q e N t ∧ IntrinsicSum Q E h t ∧
        (∀ c, rc_count Q e o c → ∃ d v, IntrinsicSum Q a c d ∧ am_mul Q e o a v c ∧
              ∃ y b' z R, ModeReading Q e o K L d b y b' z ∧ ro_positive Q e o z ∧
              (∀ U V t, ModeReading Q e o K L d b U V t → SameRow Q t z) ∧
              am_mul Q e o R z Z ∧ (∀ G, am_mul Q e o G z Z ↔ SameRow Q G R) ∧
              ShiftFit Q e o v E N R) ∧
        ∃ u v y₁ b₁ z₁ y₂ b₂ z₂ R S, IntrinsicSum Q a a u ∧ IntrinsicSum Q a u v ∧
          ModeReading Q e o K L u b y₁ b₁ z₁ ∧ ModeReading Q e o K L v b y₂ b₂ z₂ ∧
          ro_positive Q e o z₁ ∧ ro_positive Q e o z₂ ∧
          am_mul Q e o R z₁ Z ∧ am_mul Q e o S z₂ Z ∧
          ShiftFit Q e o e E N R ∧ ShiftFit Q e o r E N S ∧
          (∀ i j, ShiftFit Q e o e i j R ∧ ShiftFit Q e o r i j S ↔
            SameRow Q i E ∧ SameRow Q j N) ∧
          ∀ i j, (ShiftFit Q e o e i j R ∧ ∃ z, IntrinsicSum Q e j z ∧ IntrinsicSum Q i h z) ↔
            SameRow Q i E ∧ SameRow Q j N := by
  obtain ⟨r',s',n,j,m,i,k,l,er,rs,bb,nn,jn,si,sm,_,pn,_,_,_,_,_,mk,jl,kn,pos,_⟩ :=
    thermal_rates w ca cb nb
  have rr := (an_group w).single er two
  have ss := (an_group w).single ((ag_rows w rr am_refl am_refl).mp rs) three
  have sa := am_move w si ss am_refl am_refl
  have sn := am_move w sm ss am_refl am_refl
  have lt := ro_lt_rows w low ((an_group w).single bd bb) am_refl
  have pk := pos.mpr lt
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pn) lt)
  obtain ⟨T,h,pt,atb,_,tt,_,cut,_⟩ := thermal_ratio_unit w ca cb pa.2 nb bb
  obtain ⟨Y,B,Z,reading,py,pb,pz,ky,lb,yb,only⟩ :=
    thermal_modes w k' l' ca cb nb two three bb nn jn sa mk jl kn pn pk
  have zb := ((thermal_modes_iff w k' l' ca cb nb two three bb nn jn sa mk jl).mp reading).2.2
  obtain ⟨x,W,p,q,u,v,A,C,E,N,U,px,pw,kx,lw,sy,ex,rb,ew,tx,tw,ru,sy',rv,sb,xw,prod,uv,te,
    pe,pN,pU,rU,g,H,t,sr,gz,en,eh⟩ :=
    thermal_channels_energy w pa pt atb two three bb nn sn sa mk jl py pb ky lb yb
  exact ⟨T,Y,B,Z,x,W,E,N,U,atb,pt,⟨h,tt,cut.mp lt⟩,reading,only,py,pb,pz,yb,zb,px,pw,
    ⟨p,q,u,v,A,C,sy,ex,rb,ew,tx,tw,ru,sy',rv,sb,uv⟩,xw,prod,te,pe,pN,pU,rU,
    thermal_fit_scale w tx tw ru sy' rv sb prod yb,g,H,t,sr,gz,en,eh,
    thermal_predict w k' l' ca cb nb two three bb nn jn sa mk jl kn pn pk ky lb yb kx lw px pw
      xw prod pa en eh⟩

#print axioms thermal_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
