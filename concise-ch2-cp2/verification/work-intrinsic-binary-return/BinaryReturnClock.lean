import BinaryReturnWeak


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

local notation "L" => Links K

theorem br_start (q : br_weak K e f o) (g : Agree K (br_table L e f o))
    (miss : ¬ K e e e) (tick : br_entry L e f o e e h)
    (stop : br_stop L e f o t) (path : PencilTrack L e f o a h z t) :
    t≠e ∧ h≠e ∧ h≠o := by
  obtain ⟨w,M,rw,pair,m,me,wh⟩ := id tick
  have ea : br_axis L e e := ⟨e,.inl rfl,fun _ _ => Iff.rfl⟩
  have no (tr : PencilTrack L e f o h h e t) :=
    miss ((g e e e).mpr ⟨ea,ea,h,t,h,tick,stop,tick,tr⟩)
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst t
    exact no (fun _ init _ => init)
  · intro eq
    subst h
    apply no
    intro P init step
    apply path (fun _ y => P e y) init
    rintro a j c d prev ⟨_,_,_,i,_,_,_,l,_⟩ pulse
    have u : Grid L e f e o e := by
      obtain ⟨_,_,_,k,_,ck,_⟩ := l
      exact ⟨.inl rfl,zero_axis q.2.2.1,ident,k,o,ck,zero_axis q.2.2.1,ident,flip (m.along me)⟩
    exact step e j e d prev ⟨e,i,e,i,u,l,u,l,fun _ _ l => l⟩ pulse
  intro eq
  subst h
  apply br_not_empty q
  rintro ⟨i,pi,r⟩
  have p := r.spine
  have probes := (br_all_probes p (rl_once_of r)).mp pair
  obtain rfl := (probe_equal p (p.unit_pair (.inl rfl)) (p.unit_pair rw)).mp probes
  have sl := ob_slide pi m
  exact (lg_miss r sl me wh).2 (lg_predecessor r sl me wh)

/-- Extract the first simultaneous panel directly by induction
    on the return track. The alternative is an unchanged clock. -/
theorem br_first (path : PencilTrack L e f o a h z t) (ne : t≠e) :
    ∃ b, PencilPanel L e f o e h b e := by
  let P := fun (_ y : X) => y=e ∨ ∃ b, PencilPanel L e f o e h b e
  exact (path P (.inl rfl) (by
    rintro x y u v (rfl|prev) _ tick
    · exact .inr ⟨v,tick⟩
    exact .inr prev)).resolve_left ne

theorem br_height_ne (q : br_weak K e f o)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v) (different : h≠e) : v≠y := by
  intro eq
  subst v
  apply br_not_empty q
  rintro ⟨i,fi,r⟩
  obtain ⟨_,gf,nd,nf⟩ := ob_height r fi
  have p := r.spine
  obtain ⟨_,prod⟩ := p.product gy.2.1 gf.2.1
  have mul := p.unit_left gf.2.1
  have u := (px_grid p gf nf prod _ _).mp gy
  have z := (px_grid p gf nf mul _ _).mp gv
  obtain rfl := p.height u z (fun _ => Iff.rfl)
  exact different (p.cancel_right nd prod mul)

#print axioms br_start
#print axioms br_first
#print axioms br_height_ne
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
