import SignedUnitary

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Each coordinate comparison with the unknown action is forced by its
    three basis images. No additive or multiplicative rule for R is used. -/
theorem hp_basis_test (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R)
    (fx : hp_coords Q e o f F x) (gy : hp_coords Q e o f G y) (hz : hp_coords Q e o f H z)
    (ef : R (e,o) (F.1,x)) (eg : R (o,e) (G.1,y)) (eh : R (o,f) (H.1,z))
    {S T L N : X × X} (st : hp_action Q e o f F G H S T) (ln : R L N)
    (sl : hs_form Q e o sign S L r) : hs_form Q e o sign T N r := by
  obtain ⟨_,_,_,_,ax,tu,au⟩ := st
  obtain ⟨_,_,bl⟩ := hp_resolve w (hs_args w sl).2 L.2
  obtain ⟨i,ll⟩ := hs_total w sign bl.1.1 bl.1.1 L.2 L.2
  obtain ⟨_,_,vn⟩ := hp_resolve w (hs_args w ((law ln ln i).mp ll)).1 N.2
  obtain ⟨C,bc,_⟩ := hp_correct_total w sign bl.1
  obtain ⟨W,vw,hw⟩ := hp_correct_total w sign vn.1
  have cb := hp_correct_rev w bc
  have wv := hp_correct_rev w vw
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have a₀ : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have a₁ : hp_coords Q e o f (o,e,o) e :=
    ⟨⟨am_null w,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have a₂ : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  have d₀ : hp_dot Q e o (e,o,o) C C.1 :=
    ⟨C.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero C.1).2⟩
  have d₁ : hp_dot Q e o (o,e,o) C C.2.1 :=
    ⟨o,C.2.1,o,C.2.1,am_zero_left,am_one_left,am_zero_left,(zero C.2.1).2,(zero C.2.1).1⟩
  have d₂ : hp_dot Q e o (o,o,e) C C.2.2 :=
    ⟨o,o,C.2.2,C.2.2,am_zero_left,am_zero_left,am_one_left,(zero C.2.2).1,(zero C.2.2).1⟩
  have fw := hp_read_dot w fx vn wv ((law ef ln C.1).mp (hp_evaluate w a₀ bl cb d₀))
  have gw := hp_read_dot w gy vn wv ((law eg ln C.2.1).mp (hp_evaluate w a₁ bl cb d₁))
  have hw' := hp_read_dot w hz vn wv ((law eh ln C.2.2).mp (hp_evaluate w a₂ bl cb d₂))
  exact hp_evaluate w tu vn wv (hp_contract w hw au fw gw hw' (hp_read_dot w ax bl cb sl))

theorem hp_matrix_agree (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (fx : hp_coords Q e o f F x) (gy : hp_coords Q e o f G y) (hz : hp_coords Q e o f H z)
    (ef : R (e,o) (F.1,x)) (eg : R (o,e) (G.1,y)) (eh : R (o,f) (H.1,z))
    {S T U : X × X} (st : hp_action Q e o f F G H S T) (su : R S U) :
    SameRow Q T.1 U.1 ∧ SameRow Q T.2 U.2 := by
  have cover := (hs_preserving_rigid w law all).1
  have test {L N : X × X} {r : X} (ln : R L N) (sl : hs_form Q e o sign S L r) :
      hs_form Q e o sign T N r := hp_basis_test w law fx gy hz ef eg eh st ln sl
  obtain ⟨_,_,_,_,ax,tu,_⟩ := st
  obtain ⟨i,ss⟩ := hs_total w sign ax.1.1 ax.1.1 S.2 S.2
  have ru := (hs_args w ((law su su i).mp ss)).1
  apply hs_compare w sign (U := T) (V := U) tu.1.1 ru
  intro B rb
  obtain ⟨L,rl,N,ln,na,nx⟩ := cover B rb
  obtain ⟨r,sl⟩ := hs_total w sign ax.1.1 rl S.2 L.2
  obtain ⟨j,_,rj,_⟩ := am_star_total w (hs_axis w sl)
  exact ⟨j,hs_move w (hs_swap w (test ln sl) rj) na nx am_refl am_refl,
    hs_move w (hs_swap w ((law su ln r).mp sl) rj) na nx am_refl am_refl⟩

theorem hp_action_move (w : rw_marked Q e o f M D P)
    {S T U : X × X} (st : hp_action Q e o f F G H S T)
    (ta : SameRow Q T.1 U.1) (tx : SameRow Q T.2 U.2) : hp_action Q e o f F G H S U := by
  obtain ⟨i,j,k,l,ax,⟨ht,c,lf,sum⟩,a,b,d'⟩ := st
  exact ⟨i,j,k,l,ax,⟨⟨am_along ht.1 ta,ht.2⟩,c,lf,(ag_rows w am_refl am_refl tx).mp sum⟩,
    hp_dot_move w a ta,b,d'⟩

/-- The relation of all matrix outputs is the original action with
    equivalent names allowed for its outputs, restricted to legal inputs. -/
theorem hp_matrix_graph (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (fx : hp_coords Q e o f F x) (gy : hp_coords Q e o f G y) (hz : hp_coords Q e o f H z)
    (ef : R (e,o) (F.1,x)) (eg : R (o,e) (G.1,y)) (eh : R (o,f) (H.1,z))
    (S T : X × X) :
    hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T := by
  constructor
  · intro st
    have rs : Aligned Q e S.1 := by
      obtain ⟨_,_,_,_,ax,_⟩ := st
      exact ax.1.1
    obtain ⟨U,su⟩ := all S rs
    have eq := hp_matrix_agree w law all fx gy hz ef eg eh st su
    exact ⟨rs,U,su,am_rev eq.1,am_rev eq.2⟩
  rintro ⟨rs,U,su,ua,ux⟩
  obtain ⟨V,sv⟩ := hp_action_total w fx.1 gy.1 hz.1 S rs
  have eq := hp_matrix_agree w law all fx gy hz ef eg eh sv su
  exact hp_action_move w sv (am_trans eq.1 ua) (am_trans eq.2 ux)

/-- A total preserving action supplies its own matrix for either sign. -/
theorem hp_matrix_of (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R) :
    ∃ F G H d, hp_det Q e o F G H d ∧ hs_preserves Q e o sign (hp_action Q e o f F G H) ∧
      ∀ S T : X × X, hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T := by
  have axis {S T : X × X} (st : R S T) (rs : Aligned Q e S.1) : Aligned Q e T.1 := by
    obtain ⟨i,ss⟩ := hs_total w sign rs rs S.2 S.2
    exact (hs_args w ((law st st i).mp ss)).1
  obtain ⟨U,ef⟩ := all (e,o) am_unit
  obtain ⟨V,eg⟩ := all (o,e) (am_null w)
  obtain ⟨W,eh⟩ := all (o,f) (am_null w)
  obtain ⟨i,j,fx⟩ := hp_resolve w (axis ef am_unit) U.2
  obtain ⟨k,l,gy⟩ := hp_resolve w (axis eg (am_null w)) V.2
  obtain ⟨m,n,hz⟩ := hp_resolve w (axis eh (am_null w)) W.2
  obtain ⟨d,det⟩ := hp_det_total w fx.1 gy.1 hz.1
  have graph := hp_matrix_graph w law all fx gy hz ef eg eh
  refine ⟨(U.1,i,j),(V.1,k,l),(W.1,m,n),d,det,?_,graph⟩
  intro A B Y Z ay bz r
  obtain ⟨_,_,au,ua,ux⟩ := (graph A Y).mp ay
  obtain ⟨_,_,bv,vb,vy⟩ := (graph B Z).mp bz
  exact (law au bv r).trans ⟨fun h => hs_move w h ua ux vb vy,
    fun h => hs_move w h (am_rev ua) (am_rev ux) (am_rev vb) (am_rev vy)⟩

#print axioms hp_basis_test
#print axioms hp_matrix_agree
#print axioms hp_action_move
#print axioms hp_matrix_graph
#print axioms hp_matrix_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
