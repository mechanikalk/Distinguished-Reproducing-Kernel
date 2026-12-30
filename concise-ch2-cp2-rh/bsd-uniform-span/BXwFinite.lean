import BCeCommon
import BCuLift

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

/-- A single marked hit has only one pair of coordinate rows in the box.
    For a fixed center all eligible secants through that cell therefore
    have the same third point, including its sign. -/
theorem bxw_cell (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (as' : Box Q e o A s) (bs : Box Q e o B s)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o s p)
    (pt : BUPoint Q e o A B x y) (hit : BUHit Q e o A B p i)
    (mark : BVMarked Q e o p (BCeGate Q e o d s) i) :
    ∃ r, rc_count Q e o r ∧ ∀ a b z t m l, BCeIn Q e o s a b →
      BVCell Q e o p a b i → ¬ SameRow Q x a →
      BCuChord Q e o A B x y a b z t m l → BCeIn Q e o r z t := by
  obtain ⟨u,v,gate,cell⟩ := mark
  rcases hs_row_cases w x u with xu|ne
  · refine ⟨s,hs,?_⟩
    intro a b z t m l pair other na _
    exact (na (am_trans xu (bce_same w hp hs wide gate.1 pair cell other).1)).elim
  have uv := (bce_hit w hs as' bs hp wide gate.1 cell).mp hit
  obtain ⟨c,g,_,_,chord⟩ := bcu_secant w (be_integer w as') (be_integer w bs) pt uv ne
  obtain ⟨r,hr,inside⟩ := bce_clear w chord.2.2.1.1 chord.2.2.1.2.1
  refine ⟨r,hr,?_⟩
  intro a b z t m l pair other _ next
  obtain ⟨ua,vb⟩ := bce_same w hp hs wide gate.1 pair cell other
  obtain ⟨cz,gt⟩ := bcu_third w chord next ne ua vb
  exact bce_move w inside cz gt

/-- Scan the entire marked grid once. A miss contributes no secant,
    and at a hit one enlargement covers every lift of that cell. -/
theorem bxw_finite (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (as' : Box Q e o A s) (bs : Box Q e o B s)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o s p)
    (pt : BUPoint Q e o A B x y)
    (tally : BCeTally Q e o A B p (BCeGate Q e o d s) k) :
    ∃ r, rc_count Q e o r ∧ ∀ a b z t m l, BCeGate Q e o d s a b →
      ¬ SameRow Q x a → BCuChord Q e o A B x y a b z t m l → BCeIn Q e o r z t := by
  obtain ⟨n,_,pp,read⟩ := tally
  let covered := fun j r => ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i j →
    ∀ a b z t m l, BCeGate Q e o d s a b → BVCell Q e o p a b i → ¬ SameRow Q x a →
      BCuChord Q e o A B x y a b z t m l → BCeIn Q e o r z t
  have all : ∃ r, rc_count Q e o r ∧ covered n r := by
    refine read (fun j _ _ => ∃ r, rc_count Q e o r ∧ covered j r) ?_ ?_
    · intro j _ _ jo _ _
      refine ⟨s,hs,?_⟩
      rintro i hi ni ⟨_,ha,ia⟩
      exact (ni (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w ha)
        ((ag_rows w am_refl am_refl jo).mp ia)).1).elim
    rintro j k _ _ _ _ _ ⟨r,hr,prev⟩ jk (⟨⟨hit,mark⟩,_,_⟩|⟨miss,_,_⟩)
    · obtain ⟨u,hu,last⟩ := bxw_cell w hs as' bs hp wide pt hit mark
      obtain ⟨v,ru⟩ := (an_group w).reversible.toProbeSum.total r u
      refine ⟨v,count_add w hr hu ru,?_⟩
      intro i hi ni ik a b z t m l gate cell ne chord
      rcases hs_row_cases w i k with eq|diff
      · exact bce_extend w ⟨r,hr,an_swap w ru⟩
          (last a b z t m l gate.1 (bv_cell_move w cell am_refl am_refl eq) ne chord)
      exact bce_extend w ⟨u,hu,ru⟩
        (prev i hi ni (bqh_back w jk ik diff) a b z t m l gate cell ne chord)
    refine ⟨r,hr,?_⟩
    intro i hi ni ik a b z t m l gate cell ne chord
    have diff : ¬ SameRow Q i k := by
      intro eq
      have here := bv_cell_move w cell am_refl am_refl eq
      exact miss ⟨(bce_hit w hs as' bs hp wide gate.1 here).mpr chord.2.1,a,b,gate,here⟩
    exact prev i hi ni (bqh_back w jk ik diff) a b z t m l gate cell ne chord
  obtain ⟨r,hr,keep⟩ := all
  refine ⟨r,hr,?_⟩
  intro a b z t m l gate ne chord
  obtain ⟨i,hi,ni,inside,cell⟩ := bce_seen w hp wide pp gate.1
  exact keep i hi ni inside a b z t m l gate cell ne chord

#print axioms bxw_cell
#print axioms bxw_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
