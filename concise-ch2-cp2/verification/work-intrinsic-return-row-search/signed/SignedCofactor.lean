import SignedMatrix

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

/-- Read a minor of the two images by contracting the input minors with
    the minors of the corresponding pair of matrix rows. -/
theorem hp_minor_read (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (ab : hp_wedge Q e o A B C) (uv : hp_wedge Q e o U V W)
    (au : hp_dot Q e o A U i) (av : hp_dot Q e o A V j)
    (bu : hp_dot Q e o B U k) (bv : hp_dot Q e o B V l)
    (minor : hp_minor Q e o i j k l r) : hp_dot Q e o C W r := by
  obtain ⟨_,cw⟩ := hp_dot_total w (hp_wedge_axes w hb ab) W
  exact hp_dot_move w cw (hp_minor_unique w (hp_binet w hu hv ab uv au av bu bv cw) minor)

/-- The columns of the cofactor matrix are G × H, H × F and F × G.
    This calculation includes dependent columns. -/
theorem hp_cofactor (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) (hb : hp_axes Q e B)
    (gh : hp_wedge Q e o G H I) (hf' : hp_wedge Q e o H F J) (fg : hp_wedge Q e o F G N)
    (ab : hp_wedge Q e o A B C) (au : hp_mulVec Q e o F G H A U)
    (bv : hp_mulVec Q e o F G H B V) (uv : hp_wedge Q e o U V W) :
    hp_mulVec Q e o I J N C W := by
  have h₀ : hp_axes Q e (F.1,G.1,H.1) := ⟨hf.1,hg.1,hh.1⟩
  have h₁ : hp_axes Q e (F.2.1,G.2.1,H.2.1) := ⟨hf.2.1,hg.2.1,hh.2.1⟩
  have h₂ : hp_axes Q e (F.2.2,G.2.2,H.2.2) := ⟨hf.2.2,hg.2.2,hh.2.2⟩
  have m₀ : hp_wedge Q e o (F.2.1,G.2.1,H.2.1) (F.2.2,G.2.2,H.2.2) (I.1,J.1,N.1) :=
    ⟨hp_transpose w hh.2.1 gh.1,hp_transpose w hf.2.1 hf'.1,hp_transpose w hg.2.1 fg.1⟩
  have m₁ : hp_wedge Q e o (F.2.2,G.2.2,H.2.2) (F.1,G.1,H.1) (I.2.1,J.2.1,N.2.1) :=
    ⟨hp_transpose w hh.2.2 gh.2.1,hp_transpose w hf.2.2 hf'.2.1,hp_transpose w hg.2.2 fg.2.1⟩
  have m₂ : hp_wedge Q e o (F.1,G.1,H.1) (F.2.1,G.2.1,H.2.1) (I.2.2,J.2.2,N.2.2) :=
    ⟨hp_transpose w hh.1 gh.2.2,hp_transpose w hf.1 hf'.2.2,hp_transpose w hg.1 fg.2.2⟩
  exact ⟨hp_minor_read w hb h₁ h₂ ab m₀ au.2.1 au.2.2 bv.2.1 bv.2.2 uv.1,
    hp_minor_read w hb h₂ h₀ ab m₁ au.2.2 au.1 bv.2.2 bv.1 uv.2.1,
    hp_minor_read w hb h₀ h₁ ab m₂ au.1 au.2.1 bv.1 bv.2.1 uv.2.2⟩

/-- Transposing the original matrix after the cofactor action multiplies
    each input row by its determinant. No division occurs. -/
theorem hp_adjugate (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) (hc : hp_axes Q e C)
    (gh : hp_wedge Q e o G H I) (hf' : hp_wedge Q e o H F J) (fg : hp_wedge Q e o F G N)
    (hn : hp_dot Q e o H N d) (cw : hp_mulVec Q e o I J N C W)
    (dc : hp_smul Q e o d C S) :
    hp_dot Q e o F W S.1 ∧ hp_dot Q e o G W S.2.1 ∧ hp_dot Q e o H W S.2.2 := by
  have hi := hp_wedge_axes w hh gh
  have hj := hp_wedge_axes w hf hf'
  have hn' := hp_wedge_axes w hg fg
  have fi := hp_cyclic w hf hg hh fg gh hn
  have gj := hp_cyclic w hg hh hf gh hf' fi
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have a := am_zero_right w hc.1
  have b := am_zero_right w hc.2.1
  have c := am_zero_right w hc.2.2
  have x : hp_dot Q e o C (d,o,o) S.1 :=
    ⟨S.1,o,o,o,aq_comm w dc.1 hc.1,b,c,(zero o).1,(zero S.1).2⟩
  have y : hp_dot Q e o C (o,d,o) S.2.1 :=
    ⟨o,S.2.1,o,S.2.1,a,aq_comm w dc.2.1 hc.2.1,c,(zero S.2.1).2,(zero S.2.1).1⟩
  have z : hp_dot Q e o C (o,o,d) S.2.2 :=
    ⟨o,o,S.2.2,S.2.2,a,b,aq_comm w dc.2.2 hc.2.2,(zero S.2.2).1,(zero S.2.2).1⟩
  exact ⟨hp_dot_swap w hf (hp_contract w hf cw (hp_dot_swap w hi fi)
      (hp_dot_swap w hj (hp_dot_annul_right w hf hf')) (hp_dot_swap w hn' (hp_dot_annul w hf fg)) x),
    hp_dot_swap w hg (hp_contract w hg cw (hp_dot_swap w hi (hp_dot_annul w hg gh))
      (hp_dot_swap w hj gj) (hp_dot_swap w hn' (hp_dot_annul_right w hg fg)) y),
    hp_dot_swap w hh (hp_contract w hh cw (hp_dot_swap w hi (hp_dot_annul_right w hh gh))
      (hp_dot_swap w hj (hp_dot_annul w hh hf')) (hp_dot_swap w hn' hn) z)⟩

/-- Transport the volume functional with given representatives of the
    initial and final alternating minors. -/
theorem hp_volume_dot (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) (hb : hp_axes Q e B) (hy : hp_axes Q e Y)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (yz : hp_mulVec Q e o F G H Y Z) (ab : hp_wedge Q e o A B C)
    (uv : hp_wedge Q e o U V W) (yc : hp_dot Q e o Y C i) (di : am_mul Q e o d i r) :
    hp_dot Q e o Z W r := by
  obtain ⟨hf,hg,hh,N,fg,hn⟩ := det
  obtain ⟨I,gh⟩ := hp_total w hg H
  obtain ⟨J,hf'⟩ := hp_total w hh F
  have cw := hp_cofactor w hf hg hh hb gh hf' fg ab au bv uv
  have hc := hp_wedge_axes w hb ab
  have hw := hp_wedge_axes w (hp_vec_axes w hf hg hh bv) uv
  obtain ⟨S,dc⟩ := hp_smul_total w (ad_axis w di) C
  obtain ⟨fw,gw,hw'⟩ := hp_adjugate w hf hg hh hc gh hf' fg hn cw dc
  have sy := hp_dot_scale w (hp_dot_swap w hc yc) dc di
  exact hp_contract w hw yz fw gw hw' (hp_dot_swap w hy sy)

/-- Determinant transport for every matrix, including singular matrices. -/
theorem hp_volume_mulVec (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) (vol : hp_det Q e o A B Y i)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (yz : hp_mulVec Q e o F G H Y Z) (di : am_mul Q e o d i r) : hp_det Q e o U V Z r := by
  obtain ⟨_,hb,hy,C,ab,yc⟩ := vol
  have hu := hp_vec_axes w det.1 det.2.1 det.2.2.1 au
  have hv := hp_vec_axes w det.1 det.2.1 det.2.2.1 bv
  have hz := hp_vec_axes w det.1 det.2.1 det.2.2.1 yz
  obtain ⟨W,uv⟩ := hp_total w hu V
  exact ⟨hu,hv,hz,W,uv,hp_volume_dot w det hb hy au bv yz ab uv yc di⟩

theorem hp_volume_exact (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) (vol : hp_det Q e o A B Y i)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (yz : hp_mulVec Q e o F G H Y Z) :
    hp_det Q e o U V Z r ↔ am_mul Q e o d i r := by
  refine ⟨?_,hp_volume_mulVec w det vol au bv yz⟩
  intro h
  obtain ⟨_,di,_⟩ := am_total w (hp_det_axis w det) i
  have eq := hp_det_unique w (hp_volume_mulVec w det vol au bv yz di) h
  exact am_move w di am_refl am_refl eq

/-- Exact reproduction of every oriented volume is equivalent to
    determinant one. Testing a single unit volume gives the converse. -/
theorem hp_volume_fixed (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) :
    SameRow Q d e ↔
      ∀ A B Y U V Z i, hp_det Q e o A B Y i → hp_mulVec Q e o F G H A U →
        hp_mulVec Q e o F G H B V → hp_mulVec Q e o F G H Y Z → hp_det Q e o U V Z i := by
  constructor
  · intro de A B Y U V Z i vol au bv yz
    exact hp_volume_mulVec w det vol au bv yz (am_move w am_one_left (am_rev de) am_refl am_refl)
  intro all
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have vol : hp_det Q e o (e,o,o) (o,e,o) (o,o,e) e :=
    ⟨⟨am_unit,am_null w,am_null w⟩,⟨am_null w,am_unit,am_null w⟩,
      ⟨am_null w,am_null w,am_unit⟩,(o,o,e),hp_standard w,
      o,o,e,e,am_zero_left,am_zero_left,am_one_left,(zero e).1,(zero e).1⟩
  obtain ⟨U,au⟩ := hp_vec_total w vol.1 F G H
  obtain ⟨V,bv⟩ := hp_vec_total w vol.2.1 F G H
  obtain ⟨Z,yz⟩ := hp_vec_total w vol.2.2.1 F G H
  have de := (hp_volume_exact w det vol au bv yz).mp (all _ _ _ U V Z e vol au bv yz)
  exact am_congr w (am_one_right w (hp_det_axis w det)) de am_refl am_refl

#print axioms hp_minor_read
#print axioms hp_cofactor
#print axioms hp_adjugate
#print axioms hp_volume_dot
#print axioms hp_volume_mulVec
#print axioms hp_volume_exact
#print axioms hp_volume_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
