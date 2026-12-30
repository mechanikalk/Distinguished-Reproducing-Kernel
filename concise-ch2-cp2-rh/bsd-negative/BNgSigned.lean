import BMvReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The three weighted contributions balance exactly. Each sign
    carries at least the magnitude of the first entry. -/
theorem bng_signed (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hb : rc_count Q e o b)
    (lx : am_mul Q e o l x u) (by' : am_mul Q e o b y v)
    (uv : IntrinsicSum Q u v r) (rz : IntrinsicSum Q r z o)
    (sign : SameRow Q x a ∨ IntrinsicSum Q a x o)
    (hx : rc_count Q e o i) (hy : rc_count Q e o j) (hz : rc_count Q e o k)
    (hx' : rc_count Q e o x₁) (hy' : rc_count Q e o y₁) (hz' : rc_count Q e o z₁)
    (xx : IntrinsicSum Q x x₁ i) (yy : IntrinsicSum Q y y₁ j)
    (zz : IntrinsicSum Q z z₁ k) :
    (∃ A B C D, am_mul Q e o l i A ∧ am_mul Q e o b j B ∧
      IntrinsicSum Q A B C ∧ IntrinsicSum Q C k D ∧ Within Q e o a D) ∧
    (∃ A B C D, am_mul Q e o l x₁ A ∧ am_mul Q e o b y₁ B ∧
      IntrinsicSum Q A B C ∧ IntrinsicSum Q C z₁ D ∧ Within Q e o a D) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨U,_,li⟩ := cd_mul w hl hx
  obtain ⟨V,hV,bj⟩ := cd_mul w hb hy
  obtain ⟨W,_,lx'⟩ := cd_mul w hl hx'
  obtain ⟨Y,hY,by₁⟩ := cd_mul w hb hy'
  obtain ⟨T,UV⟩ := plus U V
  obtain ⟨R,WY⟩ := plus W Y
  obtain ⟨S,Tk⟩ := plus T k
  obtain ⟨J,Rz⟩ := plus R z₁
  have rR := bp_grid w (ag_distrib w xx lx lx' li) (ag_distrib w yy by' by₁ bj) UV uv WY
  have JS := (rc_add_zero w am_refl).mp (an_swap w (bp_grid w rR zz Tk rz Rz))
  have Si := within_trans w (be_mono w hx (be_pos w hl nl)
    (am_one_right w (cd_axis w hx)) (aq_comm w li (cd_axis w hx)))
    (within_trans w ⟨V,hV,UV⟩ ⟨k,hz,Tk⟩)
  have Jx := within_trans w (be_mono w hx' (be_pos w hl nl)
    (am_one_right w (cd_axis w hx')) (aq_comm w lx' (cd_axis w hx')))
    (within_trans w ⟨Y,hY,WY⟩ ⟨z₁,hz',Rz⟩)
  have aS : Within Q e o a S := by
    rcases sign with xa|ax
    · exact within_trans w ⟨x₁,hx',(ag_rows w xa am_refl am_refl).mp xx⟩ Si
    obtain ⟨m,ma⟩ := plus a i
    have xm := az_rotate w (an_swap w ax) ma (zero i).1
    have mx := grp.cancel xm xx am_refl
    exact within_trans w ⟨i,hx,(ag_rows w am_refl am_refl mx).mp ma⟩
      (within_trans w Jx ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr JS⟩)
  exact ⟨⟨U,V,T,S,li,bj,UV,Tk,aS⟩,⟨W,Y,R,S,lx',by₁,WY,
    (ag_rows w am_refl am_refl JS).mp Rz,aS⟩⟩

#print axioms bng_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
