import NativeRechartAtlas
import NativeRechartContact
import NativeRechartRecover

/-! When the second slot shifts, the whole incidence row is represented by a unique row of the original chart. The factor of this projective change is computed by the proof. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem row_test : RowChart Q e f o x y u ↔
    ∀ v w, IntrinsicSum Q y v w → (Q x w ↔ Q u v) := by
  have g := (sum_laws p).reversible
  constructor
  · intro r v w s
    obtain ⟨t,h,k⟩ := r w
    apply k.trans
    have step (n : ¬ Origin Q u) :=
      g.back n ((offset_at p _ _ _).mp h) s ident u (.inl rfl)
    exact ⟨fun l => p.symmetric ((step (fun z => z _ l)).mp (p.symmetric l)),
      fun l => p.symmetric ((step (fun z => z _ l)).mpr (p.symmetric l))⟩
  intro r w
  obtain ⟨_,s⟩ := g.onto y w
  exact ⟨_,(offset_at p _ _ _).mpr s,r _ _ s⟩

theorem RowChart.away (r : RowChart Q e f o x y u) : ¬ Q x y :=
  fun k => p.origin _ (p.symmetric (((row_test p).mp r o y
    ((sum_laws p).reversible.zero p.origin y).2).mp k))

theorem RowChart.same (r : RowChart Q e f o x y u) (t : RowChart Q e f o x y v) :
    SameRow Q u v := by
  intro a
  obtain ⟨_,k⟩ := sum_full p y a
  exact ((row_test p).mp r _ _ k).symm.trans ((row_test p).mp t _ _ k)

theorem same_input_scale (s : ProjectiveScale Q e a v x) (t : SameRow Q u v) :
    ProjectiveScale Q e a u x := by
  obtain ⟨_,_,gu⟩ := p.cover u
  obtain ⟨_,_,gv⟩ := p.cover v
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu gv t
  obtain ⟨_,_,r,k,g⟩ := scaled_axes p gv s
  exact (p.incidence.projective_scale p.moves _ _ _).mpr ⟨s.1,_,_,_,_,gu,r,k,g⟩

theorem shift_scaled (anc : Anchor Q e) (h : Projective.form Q e true x y a)
    (na : ¬ Origin Q a) (sc : ProjectiveScale Q e a u x) : RowChart Q e f o x y u := by
  obtain ⟨_,m,mo,ma,mx⟩ := ((point_scale p _ _ _).mpr sc).resolve_left
    (fun k => na (k.1.symm ▸ p.origin))
  have ra := sc.1
  apply (row_test p).mpr
  intro v w s
  obtain ⟨b,rb,t,_⟩ := pair_value p u v
  obtain ⟨_,ab⟩ := p.product ra rb
  obtain ⟨z,l⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) rb
  obtain ⟨_,az⟩ := p.product ra l.1
  have f : Projective.form Q e true u v z :=
    ⟨b,t,(p.incidence.projective_plus p.moves _ _ _).mpr l⟩
  have w' := form_translation p h (pair_left p m mo ma mx t ab) s
    (p.left_dist l (p.unit_right ra) ab az)
  exact (contact_level p anc w').trans (Iff.trans
    ⟨fun eq => cancel_factor p.incidence.rays na (eq ▸ az) (p.times_zero_right ra),
     fun eq => p.incidence.rays.single az (eq.symm ▸ p.times_zero_right ra)⟩
    (contact_level p anc f).symm)

theorem row_scaled (anc : Anchor Q e) (h : Projective.form Q e true x y a)
    (r : RowChart Q e f o x y u) :
    ¬ Origin Q a ∧ ProjectiveScale Q e a u x := by
  have na : ¬ Origin Q a := fun n => r.away p ((contact_level p anc h).mpr (p.pin n))
  have ra : Radial Q e a := by
    obtain ⟨_,_,t⟩ := h
    exact ((p.incidence.projective_plus p.moves _ _ _).mp t).1
  obtain ⟨_,m,mo,ma⟩ := p.normalize ra na
  obtain ⟨_,mx⟩ := m.onto x
  have s := move_scale p m mo ma mx
  exact ⟨na,same_input_scale p s (r.same p (shift_scaled p anc h na s))⟩

theorem row_domain (anc : Anchor Q e) (x y : X) :
    (∃ u, RowChart Q e f o x y u) ↔ ¬ Q x y := by
  refine ⟨fun ⟨_,r⟩ => r.away p,fun n => ?_⟩
  obtain ⟨a,ra,h,_⟩ := form_value p true x y
  have na : ¬ Origin Q a := fun k => n ((contact_level p anc h).mpr (p.pin k))
  obtain ⟨_,m,mo,ma⟩ := p.normalize ra na
  obtain ⟨_,mx⟩ := m.onto x
  exact ⟨_,shift_scaled p anc h na (move_scale p m mo ma mx)⟩

#print axioms row_test
#print axioms RowChart.away
#print axioms RowChart.same
#print axioms same_input_scale
#print axioms shift_scaled
#print axioms row_scaled
#print axioms row_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
