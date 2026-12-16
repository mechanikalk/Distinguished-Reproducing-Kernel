import ReturnUniformAddition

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


variable {P R U V A B T : X → X → Prop}

theorem uf_radial (g : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    Radial Q e a := by
  have l := ex_live_e g.1 g.2.1
  exact ge_aligned l (fun eq => l ((uf_classify g e).1.mpr eq)) g.2.2.1 (d.1.aligned ea)

/-- At a radial contact t of e take the paired square root U,V
    with U²(e)=t. Then V²(t)=e, by symmetry and uniqueness on the ray. -/
theorem uf_square_contact (g : gr_base Q e o M)
    (rt : Radial Q e t) (et : Q e t) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ U a t ∧ V t b ∧ V b e ∧ Q a b := by
  have nt : t≠o := fun eq => (gr_origin g).1 _ (eq ▸ g.1 _ _ et)
  obtain ⟨U,V,_,_,a,_,_,d,_,_,_,ea,at',_⟩ :=
    ((uf_square g t t rt rt).resolve_left nt).resolve_left nt
  have v := sc_swap g.1 d
  obtain ⟨b,tb⟩ := v.1.1 t
  obtain ⟨w,bw⟩ := v.1.1 b
  have ew : Aligned Q e w := ((sc_double v).1.2.2 (show Chain V V t w from ⟨b,tb,bw⟩) e).mp
    ⟨t,rt,fun _ => Iff.rfl⟩
  have ab := (d.2.2 ea tb).mp et
  have wt := g.1 _ _ ((d.2.2 at' bw).mp ab)
  have eq := uf_pin g (x:=e) (.inl rfl) (fun k => (ge_touch ew et wt k).symm)
  exact ⟨U,V,a,b,d,ea,at',tb,eq ▸ bw,ab⟩

/-- The two orders of the paired actions agree at all inputs. -/
theorem uf_commute (g : gr_base Q e o M) (d : sc_pair Q U V) (p : sc_pair Q A B)
    (xy : Chain A U x y) (xz : Chain U A x z) : SameRow Q y z := by
  have l := ex_live_e g.1 g.2.1
  obtain ⟨t,_,et⟩ := uf_positive g
  have cross := ge_pair_cross et (ge_prior g.1 (gr_origin g).1 l (uf_local g)) d
  exact ge_commute g.1 l (fun eq => l ((uf_classify g e).1.mpr eq)) g.2.2.1 d cross p xy xz

/-- Two incident radial points are interchanged by a common action.
    They have been constructed without a choice of polarity sign. -/
theorem uf_exchange (g : gr_base Q e o M) :
    ∃ a b U V, Radial Q e a ∧ sc_pair Q U V ∧ U a b ∧ U b a ∧ Q a b := by
  obtain ⟨t,rt,et⟩ := uf_positive g
  obtain ⟨U,V,a,b,d,ea,at',tb,be,ab⟩ := uf_square_contact g rt et
  have v := sc_swap g.1 d
  have p := sc_join d v
  have ra := uf_radial g d ea
  obtain ⟨w,bw⟩ := p.1.1 b
  have row := uf_commute g d v (show Chain V U b a from ⟨e,be,ea⟩) bw
  exact ⟨_,_,_,_,ra,p,⟨t,at',tb⟩,(uf_pin g ra (fun k => (row k).symm)) ▸ bw,ab⟩

/-- Either polarity has a loop, or the interchanged points sum to
    zero. Their sum is fixed, so a nonzero sum forces every row fixed. -/
theorem uf_sign (g : gr_base Q e o M) (d : sc_pair Q U V)
    (ab : U a b) (ba : U b a) (hit : Q a b) :
    Q a a ∨ IntrinsicSum Q a b o := by
  have law := uf_addition g
  obtain ⟨s,sum⟩ := law.reversible.total a b
  rcases (uf_classify g s).2 with eq|⟨t,st⟩
  · exact .inr (eq ▸ sum)
  obtain ⟨w,sw⟩ := d.1.1 s
  have fixed := law.comm sum (uf_linear g d ab ba sw sum)
  obtain ⟨p,oo⟩ := uf_pair g d
  have same := uf_centred g p oo (fun z => z t st) sw fixed ab
  exact .inl ((same a).mpr (g.1 _ _ hit))

#print axioms uf_radial
#print axioms uf_square_contact
#print axioms uf_commute
#print axioms uf_exchange
#print axioms uf_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
