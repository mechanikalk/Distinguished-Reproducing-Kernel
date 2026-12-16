import FiniteEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s d : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


theorem approx_pair (h : Basis.Basic Q e f i) (m : Mobile Q e f i)
    (pr : Printed Q e i U) (v : U k x) : RatioPair Q e f i x := by
  obtain ⟨_,_,_,_,out⟩ := pr
  obtain ⟨_,_,u⟩ := (out _ _).mp v
  exact site_ratio_pair m h.turning (site_iff_expr.mpr ⟨_,u⟩)

/- Subtraction preserves the rational real and imaginary parts.
   Build the negative using the same minus unit on both components. -/
theorem approx_gap (p : Spine Q e f o) (m : Mobile Q e f i)
    (rx : RatioPair Q e f i x) (ry : RatioPair Q e f i y)
    (add : Plus Q e f y d x) : RatioPair Q e f i d := by
  have g := m.panel.moves
  obtain ⟨_,opp⟩ := g.solve p.origin (.inl rfl) (zero_axis p.origin)
  have neg := sr_neg m (sr_unit m) ⟨_,p.origin,opp⟩
  have ay := ((m.panel.plus_iff _ _ _).mpr add).1
  obtain ⟨_,prod⟩ := p.product (sr_axis m neg) ay
  have z := g.plus_zero ((m.panel.plus_iff _ _ _).mpr add).2.1 p.origin
  have cancel := p.right_dist opp (m.panel.drawing_comm
    (g.times_one m.panel.reflection ay)) prod (p.times_zero_left ay)
  exact ratio_pair_add m rx (ratio_pair_scale m ry neg prod)
    (Direction.Gap.ungroup m.panel (g.commute p.origin add) cancel z)

theorem approx_near (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (rx : RatioPair Q e f i x) (ry : RatioPair Q e f i y)
    (pa : Positive Q e a) (dbl : Plus Q e f a a b) (inv : Times Q e f k b e)
    (v : Ball Q e x y a) : Flow.Near Q e x y k := by
  obtain ⟨_,ny,_⟩ := ratio_pair_norm m h.turning ry
  obtain ⟨_,sub,small⟩ := (ball_iff m (norm_input ny) pa).mp v
  obtain ⟨_,norm,ratio⟩ := ratio_pair_norm m h.turning (approx_gap p m rx ry sub)
  obtain ⟨_,pg,add⟩ := strict_remainder p anc m norm ratio small pa dbl
  have pk := pos_inv m (pos_add m pa pa dbl) (h.drawing_comm inv)
  obtain ⟨_,nk⟩ := p.product (norm_output norm) (pos_axis m pk)
  obtain ⟨_,gk⟩ := p.product (pos_axis m pg) (pos_axis m pk)
  have sum := p.right_dist add nk gk (h.drawing_comm inv)
  exact ⟨_,_,_,_,(m.panel.plus_iff _ _ _).mpr sub,(h.square_norm_iff _ _).mpr norm,
    (m.panel.times_iff _ _ _).mpr nk,pos_mul m pg pk gk,(m.panel.plus_iff _ _ _).mpr sum⟩

#print axioms approx_pair
#print axioms approx_gap
#print axioms approx_near

/- A late sample lies in the earlier refined ball by monotonicity
   of reciprocal radii. No sequence of chosen radii is required. -/
theorem approx_late (h : Basis.Basic Q e f i) (m : Mobile Q e f i)
    {u : Nat → X} (disp : Basis.Displays Q e f u U)
    (fit : ∀ (n : Nat) (j a : X), Numeral Q e f (refined n) j → Radius Q e j a →
      Ball Q e (u n) z a)
    {n : Nat} (nj : Numeral Q e f n j)
    (nw : Numeral Q e f (refined n) w) (rt : Radius Q e w t)
    (ml : Mark Q e r) (jl : Later Q e j r) (vx : U r x) : Ball Q e x z t := by
  obtain ⟨l,nl⟩ := (Basis.mark_iff_numeral h _).mp ml
  obtain ⟨L,nL⟩ := h.number (refined l)
  have mw := (Basis.mark_iff_numeral h _).mpr ⟨_,nw⟩
  have mL := (Basis.mark_iff_numeral h _).mpr ⟨_,nL⟩
  have late := (Basis.later_iff h nw nL).mpr (refined_mono ((Basis.later_iff h nj nl).mp jl))
  obtain ⟨_,ra,_⟩ := radius_exists m mL
  rw [← (disp nl _).mp vx]
  exact radius_shrink m mw mL late rt ra (fit l L _ nL ra)

/- A pair of samples shares the actual target point, giving the two
   displacements in the triangle bound. This leaves enough room to
   witness positive rational slack in the fast graph. -/
theorem approx_fast (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    {u : Nat → X} (pr : Printed Q e i U) (disp : Basis.Displays Q e f u U)
    (fit : ∀ (n : Nat) (j a : X), Numeral Q e f (refined n) j → Radius Q e j a →
      Ball Q e (u n) z a) : FastGraph Q e U := by
  intro j l r mj ml mr jl jr x y vx vy k step
  obtain ⟨n,nj⟩ := (Basis.mark_iff_numeral h _).mp mj
  have nk : Numeral Q e f n.succ k := ⟨j,nj,(m.panel.plus_iff _ _ _).mp step⟩
  obtain ⟨a,⟨k',next,inv⟩,pa⟩ := radius_exists m mj
  have eq := m.panel.moves.single p.origin ((m.panel.plus_iff _ _ _).mp next)
    ((m.panel.plus_iff _ _ _).mp step)
  subst k'
  have ka := (m.panel.inverse_iff _ _).mp inv
  obtain ⟨_,_,mn,ph,ha,ih⟩ := double_mark h p m nk pa ka
  obtain ⟨_,_,pn,pq,qh,iq⟩ := double_mark h p m mn ph ih
  obtain ⟨_,_,rn,prr,rq,ir⟩ := double_mark h p m pn pq iq
  obtain ⟨_,_,sn,ps,sr,is'⟩ := double_mark h p m rn prr ir
  obtain ⟨l₀,t,tn,pt,ts,it⟩ := double_mark h p m sn ps is'
  change Numeral Q e f (refined n).succ l₀ at tn
  obtain ⟨w,nw,wl⟩ := tn
  have rt : Radius Q e w t :=
    ⟨_,(m.panel.plus_iff _ _ _).mpr wl,(m.panel.inverse_iff _ _).mpr it⟩
  have rx := approx_pair h m pr vx
  have ry := approx_pair h m pr vy
  obtain ⟨_,ny,_⟩ := ratio_pair_norm m h.turning ry
  have near := ball_join m (norm_input ny) pt ts sr (approx_late h m disp fit nj nw rt ml jl vx)
    (ball_reverse m pt (approx_late h m disp fit nj nw rt mr jr vy))
  exact approx_near h p anc m rx ry ph ha ka
    (radius_extend m (pos_rep m pq) qh (radius_extend m (pos_rep m prr) rq near))

#print axioms approx_late
#print axioms approx_fast

/- Any specified sequence of Gaussian samples satisfying the refined
   incidence estimates yields a live paired run through its target. -/
theorem approx_run (h : Basis.Basic Q e f i) (d : DualTests Q e f o)
    (m : Mobile Q e f i) (gen : Generator Q e i) (twin : TwinRepresentative Q e f)
    (_rx : Radial Q e x) {C : Nat → GaussianCode} {u : Nat → X}
    (vals : Realizes Q e f i C u)
    (fit : ∀ (n : Nat) (j a : X), Numeral Q e f (refined n) j → Radius Q e j a →
      Ball Q e (u n) x a) : ∃ U, PairedRun Q e f U ∧ Intersects Q e U x := by
  obtain ⟨U,pr,idx⟩ := Basis.trace_of_stream h C
  have disp : Basis.Displays Q e f u U := (Basis.displays_iff h idx).mpr vals
  have g := d.1.geometry
  have speed := approx_fast h g.spine g.anchor m pr disp fit
  refine ⟨U,⟨i,gen,pr,speed,paired_of_twin twin (Basis.printed_live h idx vals)⟩,?_⟩
  intro j mj y vy
  obtain ⟨n,nj⟩ := (Basis.mark_iff_numeral h _).mp mj
  obtain ⟨w,nw⟩ := h.number (refined n)
  have mw := (Basis.mark_iff_numeral h _).mpr ⟨_,nw⟩
  have late := (Basis.later_iff h nj nw).mpr (refined_le n)
  obtain ⟨a,ra,_⟩ := radius_exists m mj
  obtain ⟨b,rb,_⟩ := radius_exists m mw
  rw [← (disp nj _).mp vy]
  exact ⟨a,x,ra,radius_shrink m mj mw late ra rb (fit n w b nw rb),.inl rfl⟩

#print axioms approx_run
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

