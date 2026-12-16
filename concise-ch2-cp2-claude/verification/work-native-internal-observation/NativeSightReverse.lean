import NativeSightChange

/-! Every solution gives the same comparison table on every admissible choice of transverse mark and on every permitted substitution in the point positions. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem Window.datum (w : Window K e f o) (d : Datum K a b c) : Datum K e f o := by
  obtain ⟨rfl,rfl⟩ := w.marks d
  have t := w.tests (links_tests d)
  have v := (renew_unique t d (datum_links d)).2
  have s := survey_change (renew_output t).1 (L:=K) (fun x y z => (v x y z).symm)
  exact s.near.datum ((renew_fixed s).mp v)

theorem datum_read (d : Datum K e f o) : Agree K (SightRead (Links K) K e f o) := by
  have t := links_tests d
  have p := t.1.geometry.spine
  have c : Abelian (Links K) e f := (dilation_abelian p t.1.geometry.anchor).mp t.2
  have g := observed_of_datum d (datum_links d)
  intro x y z
  exact (g.2.2.2 x y z).trans ((derivation_scan p c K x y z).symm.trans
    ((consequence_iff p K x y z).symm.trans (sight_read p.thin K e f o x y z).symm))

theorem datum_variation (d : Datum K e f o) (h : Variation K e f x y) : SameRow (Links K) x y := by
  rcases h with r|⟨a,b⟩
  · exact fun t => (Transport.links (role_transport_iff.mp (datum_action d))).edge r
      (show Role K t t from .inl rfl)
  exact (links_tests d).1.geometry.spine.separate a b

theorem datum_substitute (d : Datum K e f o) : Transport K (Variation K e f) := by
  have j := observed_of_datum d (datum_links d)
  have p := j.spine
  have row {x y : X} (h : Variation K e f x y) : SameRow (Links K) x y :=
    datum_variation d h
  refine ⟨fun x => ⟨x,variation_self _ _ _ x⟩,fun x => ⟨x,variation_self _ _ _ x⟩,?_⟩
  intro x y u v xu yv
  apply j.probes x y u v
  intro D g
  have step {a b i j : X} (ai : Variation K e f a i) (bj : Variation K e f b j)
      (k : ProbeHit (Links K) D a b) : ProbeHit (Links K) D i j := by
    obtain ⟨t,h,r⟩ := k
    obtain ⟨l,m⟩ := g.total j
    have n : ¬ Origin (Links K) a := fun z => z t r
    have z := g.compatible n (show Same (Links K) a b j from fun w _ => row bj w) h m
    exact ⟨l,m,(row ai l).mp (p.symmetric ((z a (.inl rfl)).mp (p.symmetric r)))⟩
  exact ⟨step xu yv,step xu.symm yv.symm⟩

theorem datum_reply (d : Datum K e f o) (r : Reply K L) : Agree K L := by
  obtain ⟨a,b,c,w,v⟩ := r
  have t := w.datum d
  have eq := datum_read t
  rcases v with rfl|rfl
  · exact eq
  intro x y z
  exact ⟨fun k => ⟨x,y,variation_self _ _ _ _,variation_self _ _ _ _,(eq x y z).mp k⟩,
    fun ⟨u,v,l,r,k⟩ => ((datum_substitute t).2.2 l r z).mpr ((eq u v z).mpr k)⟩

theorem datum_reflects (d : Datum K e f o) : Reflects K :=
  matches_all_of_same (R:=Reply K) ⟨_,e,f,o,datum_window d,.inl rfl⟩ (fun _ => datum_reply d)

theorem reflects_iff : Reflects K ↔ ∃ e f o, Datum K e f o :=
  ⟨fun m => by
    obtain ⟨_,_,_,w⟩ := m.window
    exact ⟨_,_,_,m.datum w⟩,fun ⟨_,_,_,d⟩ => datum_reflects d⟩

theorem window_iff : Window K e f o ∧ Reflects K ↔ Datum K e f o :=
  ⟨fun h => h.2.datum h.1,fun d => ⟨datum_window d,datum_reflects d⟩⟩

#print axioms Window.datum
#print axioms datum_read
#print axioms datum_variation
#print axioms datum_substitute
#print axioms datum_reply
#print axioms datum_reflects
#print axioms reflects_iff
#print axioms window_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
