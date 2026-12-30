import ParticleResponseReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d r s t u v x y z A B C : X}

/-- For the three remaining powers, split the other factors between
    the two arguments in every degree. In descending order these
    polynomials are s² + st + t², s + t and the unit. -/
def SecantFactors (Q : X → X → Prop) (e o s t A B C : X) : Prop :=
  ∃ u v x y, am_mul Q e o s s u ∧ am_mul Q e o s t v ∧ am_mul Q e o t t x ∧
    IntrinsicSum Q u v y ∧ IntrinsicSum Q y x A ∧ IntrinsicSum Q s t B ∧ SameRow Q C e

/-- The polynomial readings are unique as rows, including on the
    diagonal where their products with the displacement all vanish. -/
theorem particle_secant_rows (w : rw_marked Q e o f M D₀ P)
    (base : SecantFactors Q e o s t A B C) :
    SecantFactors Q e o s t a b c ↔ SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C := by
  obtain ⟨u,v,x,y,ss,st,tt,uv,yx,sum,ce⟩ := base
  have g := an_group w
  constructor
  · rintro ⟨_,_,_,_,ss',st',tt',uv',yx',sum',ce'⟩
    have uu := am_congr w ss' ss am_refl am_refl
    have vv := am_congr w st' st am_refl am_refl
    have xx := am_congr w tt' tt am_refl am_refl
    have yy := g.single ((ag_rows w uu vv am_refl).mp uv') uv
    exact ⟨g.single ((ag_rows w yy xx am_refl).mp yx') yx,g.single sum' sum,
      am_trans ce' (am_rev ce)⟩
  rintro ⟨aA,bB,cC⟩
  exact ⟨u,v,x,y,ss,st,tt,uv,(ag_rows w am_refl am_refl aA).mpr yx,
    (ag_rows w am_refl am_refl bB).mpr sum,am_trans cC ce⟩

/-- For t + d = s the same d carries the lower power reading to
    the upper one in each of the three identities. There is no
    division by the displacement. -/
theorem particle_secant_factor (w : rw_marked Q e o f M D₀ P)
    (factors : SecantFactors Q e o s t A B C) (td : IntrinsicSum Q t d s) :
    ∃ u v x y i j k, am_mul Q e o s s u ∧ am_mul Q e o t t v ∧
      am_mul Q e o s u x ∧ am_mul Q e o t v y ∧
      am_mul Q e o A d i ∧ am_mul Q e o B d j ∧ am_mul Q e o C d k ∧
      IntrinsicSum Q y i x ∧ IntrinsicSum Q v j u ∧ IntrinsicSum Q t k s := by
  obtain ⟨u,m,v,p,ss,st,tt,um,pv,sum,ce⟩ := factors
  have g := an_group w
  have rs := ad_axis w ss
  have rt := ad_axis w tt
  have rv := am_closed w tt rt
  have rb := an_sum_axis w rs rt sum
  obtain ⟨_,sB,_⟩ := am_total w rs B
  have sp := am_move w sB am_refl am_refl (g.single (ag_distrib w sum ss st sB) um)
  have ra := an_sum_axis w (am_closed w sp rb) rv pv
  obtain ⟨_,dt,_⟩ := am_total w rt d
  obtain ⟨_,ds,_⟩ := am_total w rs d
  obtain ⟨j,bj,_⟩ := am_total w rb d
  have vm := ag_distrib w td tt dt (aq_comm w st rt)
  have mu := ag_distrib w td st ds ss
  have vu := az_rotate w vm (ad_right w g (an_swap w sum) dt ds bj) mu
  obtain ⟨x,su,_⟩ := am_total w rs u
  obtain ⟨y,tv,_⟩ := am_total w rt v
  obtain ⟨_,sv,_⟩ := am_total w rs v
  obtain ⟨_,vd,_⟩ := am_total w rv d
  obtain ⟨_,sj,_⟩ := am_total w rs j
  obtain ⟨i,ai,_⟩ := am_total w ra d
  have ym := ag_distrib w td (aq_comm w tv rv) vd (aq_comm w sv rv)
  have mx := ag_distrib w vu sv sj su
  have yx := az_rotate w ym (ad_right w g (an_swap w pv) vd (am_compose w sp bj sj) ai) mx
  exact ⟨u,v,x,y,i,j,d,ss,tt,su,tv,ai,bj,am_move w am_one_left (am_rev ce) am_refl am_refl,
    yx,vu,td⟩

/-- Every pair of scalar rows supplies the common factors, and
    the three differences use these factors at any displacement. -/
theorem particle_secant (w : rw_marked Q e o f M D₀ P)
    (rs : Aligned Q e s) (rt : Aligned Q e t) :
    ∃ A B C, SecantFactors Q e o s t A B C ∧
      (∀ a b c, SecantFactors Q e o s t a b c ↔
        SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C) ∧
      ∀ d, IntrinsicSum Q t d s → ∃ u v x y i j k,
        am_mul Q e o s s u ∧ am_mul Q e o t t v ∧
        am_mul Q e o s u x ∧ am_mul Q e o t v y ∧
        am_mul Q e o A d i ∧ am_mul Q e o B d j ∧ am_mul Q e o C d k ∧
        IntrinsicSum Q y i x ∧ IntrinsicSum Q v j u ∧ IntrinsicSum Q t k s := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,ss,_⟩ := am_total w rs s
  obtain ⟨v,st,_⟩ := am_total w rs t
  obtain ⟨x,tt,_⟩ := am_total w rt t
  obtain ⟨y,uv⟩ := add u v
  obtain ⟨A,yx⟩ := add y x
  obtain ⟨B,sum⟩ := add s t
  have base : SecantFactors Q e o s t A B e := ⟨u,v,x,y,ss,st,tt,uv,yx,sum,am_refl⟩
  exact ⟨A,B,e,base,fun _ _ _ => particle_secant_rows w base,
    fun _ td => particle_secant_factor w base td⟩

/-- At two unit arguments each split contributes exactly one unit. -/
theorem particle_secant_at_unit (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    SecantFactors Q e o e e t r e :=
  ⟨e,e,e,r,am_one_left,am_one_left,am_one_right w am_unit,two,three,two,am_refl⟩

theorem particle_secant_unit (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    SecantFactors Q e o e e A B C ↔ SameRow Q A t ∧ SameRow Q B r ∧ SameRow Q C e :=
  particle_secant_rows w (particle_secant_at_unit w two three)

#print axioms SecantFactors
#print axioms particle_secant_rows
#print axioms particle_secant_factor
#print axioms particle_secant
#print axioms particle_secant_at_unit
#print axioms particle_secant_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
