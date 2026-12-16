import RowAreaBasis

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Change of oriented area on one ordered pair. -/
def raq_effect (Q : X → X → Prop) (e f o x y q i j : X) :=
  ∀ {u v a b}, rmv Q e o x y i u → rmv Q e o x y j v → wa Q e f o i j a →
    am_mul Q e o q a b → wa Q e f o u v b

theorem raq_flip (w : rw_marked Q e o f M D P)
    (g : raq_effect Q e f o x y q i j) : raq_effect Q e f o x y q j i := by
  intro v u a b mv mu h t
  obtain ⟨c,ac,_⟩ := (an_group w).inverse a
  obtain ⟨d,cd,_⟩ := am_total w (ad_axis w t) c
  exact wa_flip w (g mu mv (wa_flip w h ac) cd)
    (an_swap w (ag_distrib w ac t cd (am_zero_right w (ad_axis w t))))

theorem raq_grow (w : rw_marked Q e o f M D P)
    (m : am_mul Q e o c i j) (g : raq_effect Q e f o x y q i k) :
    raq_effect Q e f o x y q j k := by
  intro v t a b mv mt h ab
  obtain ⟨u,mu⟩ := rmv_total w x y i
  obtain ⟨s,cu,_⟩ := am_total w (ad_axis w m) u
  have cv := am_move w cu am_refl am_refl (rmv_unique w (raq_linear w mu m cu) mv)
  obtain ⟨d,hd⟩ := wa_total w i k
  obtain ⟨l,dl,_⟩ := am_total w (ad_axis w m) d
  have da := am_move w dl am_refl am_refl (wa_unique w (wa_scale w hd m dl) h)
  obtain ⟨p,dp,_⟩ := am_total w (ad_axis w ab) d
  exact wa_scale w (g mu mt hd dp) cv (raq_cross w dp da ab)

theorem raq_join (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q i j l)
    (g : raq_effect Q e f o x y q i k) (r : raq_effect Q e f o x y q j k) :
    raq_effect Q e f o x y q l k := by
  intro z t a b mz mt h ab
  obtain ⟨u,mu⟩ := rmv_total w x y i
  obtain ⟨v,mv⟩ := rmv_total w x y j
  have law := (an_group w).reversible
  obtain ⟨m,uv⟩ := law.total u v
  have uz := (ag_rows w am_refl am_refl (rmv_unique w (raq_add_map w mu mv s uv) mz)).mp uv
  obtain ⟨c,hc⟩ := wa_total w i k
  obtain ⟨d,hd⟩ := wa_total w j k
  obtain ⟨n,cd⟩ := law.total c d
  have ca := (ag_rows w am_refl am_refl (wa_unique w (wa_add w hc hd s cd) h)).mp cd
  obtain ⟨p,cp,_⟩ := am_total w (ad_axis w ab) c
  obtain ⟨r',dr,_⟩ := am_total w (ad_axis w ab) d
  exact wa_add w (g mu mt hc cp) (r mv mt hd dr) uz (ag_distrib w ca cp dr ab)

theorem raq_diagonal (w : rw_marked Q e o f M D P) :
    raq_effect Q e f o x y q i i := by
  intro u v a b mu mv h ab
  have bo := (am_zero w ab).mpr (.inr (wa_unique w h (wa_self w i)))
  exact wa_compat w (wa_self w u) am_refl (rmv_unique w mu mv) (am_rev bo)

/-- The frame computation extends to all probes, including at singular pairs. -/
theorem raq_factor (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (s : IntrinsicSum Q e a q) (i j : X) :
    raq_effect Q e f o x y q i j := by
  have ef : raq_effect Q e f o x y q e f := by
    intro u v b c mu mv hb bc
    have cq := am_congr w bc (am_one_right w (ad_axis w bc)) (am_refl)
      (wa_unique w hb (wa_unit w))
    exact wa_compat w (raq_basis w mu mv h s) am_refl am_refl (am_rev cq)
  have extend {k : X} (a : raq_effect Q e f o x y q e k)
      (b : raq_effect Q e f o x y q f k) (l : X) : raq_effect Q e f o x y q l k :=
    raq_span w (fun r => raq_effect Q e f o x y q r k) a b
      (fun m p => raq_grow w m p) (fun m p r => raq_join w m p r) l
  intro u v c d hu hv hc m
  exact extend (raq_flip w (extend (raq_diagonal w) (raq_flip w ef) j))
    (raq_flip w (extend ef (raq_diagonal w) j)) i hu hv hc m

#print axioms raq_effect
#print axioms raq_flip
#print axioms raq_grow
#print axioms raq_join
#print axioms raq_diagonal
#print axioms raq_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
