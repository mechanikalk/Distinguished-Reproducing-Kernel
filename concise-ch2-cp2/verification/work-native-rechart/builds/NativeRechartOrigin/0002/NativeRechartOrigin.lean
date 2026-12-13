import NativeRechartLaw

/-! A constant row and one-way return of contacts supply the geometric motions and the contact normalization. No assumption of unique labels is used here. -/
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

def ChartBase (Q : X → X → Prop) (e f o : X) :=
  Origin Q o ∧ (∀ {x y}, Q x y → Q y x) ∧ ExchangeAxes Q e f ∧ Rotation Q e o ∧
    Distinguished Q e f o

def ChartSample (Q : X → X → Prop) (e f o : X) :=
  let K := ChartVolume Q e f o
  ChartBase Q e f o ∧ (∃ z, ConstantRow K o z) ∧
    (∀ y, ¬ K o y o) ∧ ∀ a, Radial Q e a → K a e o → Q a e

def ChartTest (Q : X → X → Prop) (e f o : X) :=
  ChartSample Q e f o ∧ ∀ a z, Radial Q e a → Q a e →
    ConstantRow (ChartVolume Q e f o) o z → Q a z

theorem chart_base (p : Spine Q e f o) : ChartBase Q e f o :=
  ⟨p.origin,fun h => p.symmetric h,p.exchange,spine_rotation p,distinguished_spine p⟩

theorem chart_entry (v : ∃ z, ConstantRow (ChartVolume Q e f o) o z)
    (blank : ∀ y, ¬ ChartVolume Q e f o o y o) : EntryRows Q e f o := by
  obtain ⟨_,g⟩ := v
  intro y w
  obtain ⟨h,t⟩ := g y
  rcases h with ⟨n,_⟩|⟨_,_,_,r,_⟩
  · exact (blank y (chart_missing n)).elim
  obtain ⟨_,d⟩ := t _ r w
  exact ⟨_,_,r.1,d⟩

theorem ChartSample.spine (h : ChartSample Q e f o) : Spine Q e f o := by
  obtain ⟨⟨ho,s,a,t,d⟩,v,b,_⟩ := h
  exact entry_spine ho s a t d (chart_entry v b)

theorem chart_pole (p : Spine Q e f o) (g : Projective.form Q e true x y o) :
    ChartVolume Q e f o x y o :=
  chart_missing (fun ⟨_,v⟩ => value_regular p v.2 g p.origin)

theorem ChartSample.anchor (h : ChartSample Q e f o) : Anchor Q e := by
  have p := h.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,s⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  have v := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin s)
  exact ⟨o,_,p.origin,v.1,v.2.2.2,h.2.2.2 _ v.1 (chart_pole p (p.unit_form s))⟩

theorem chart_center (p : Spine Q e f o) (y : X) : FiniteChart Q e f o o y o := by
  have l := (sum_laws p).reversible
  refine ⟨(row_test p).mpr (fun v w _ => ⟨fun k => (p.origin w k).elim,
    fun k => (p.origin v k).elim⟩),o,o,(read_pair p _ _ _).mpr (pair_zero_left p y),
    .inl ⟨rfl,rfl⟩,(point_shift p _ _ _).mpr (l.zero p.origin o).2⟩

theorem vector_center (p : Spine Q e f o) (y w : X) : ChartVector Q e o o y o w w := by
  obtain ⟨a,r,t,_⟩ := pair_value p w y
  obtain ⟨_,g⟩ := scale_full p r o
  have add := (point_shift p _ _ _).mpr ((sum_laws p).reversible.zero p.origin w).2
  exact ⟨a,o,w,o,o,(read_pair p _ _ _).mpr t,
    (point_scale p _ _ _).mpr (padded_scale p g ▸ g),add,
    (read_pair p _ _ _).mpr (pair_zero_left p y),.inl ⟨rfl,rfl⟩,add⟩

theorem chart_seed (p : Spine Q e f o) (g : GeneratedPair Q e f e f z) :
    ConstantRow (ChartVolume Q e f o) o z := by
  intro y
  refine ⟨.inr ⟨o,e,f,chart_center p y,vector_center p y e,vector_center p y f,
    (exterior_iff p _ _ _).mpr g⟩,?_⟩
  intro u c w
  have eq := c.1.same p (chart_center p y).1
  have ident := p.pin (x:=u) (fun t h => p.origin _ ((eq t).mp h))
  exact ⟨w,ident.symm ▸ vector_center p y w⟩

theorem ChartTest.start (h : ChartTest Q e f o) : Start Q e f o := by
  have p := h.1.spine
  obtain ⟨_,a,ho,ra,add,k⟩ := h.1.anchor
  have seed (z : X) (v : GeneratedPair Q e f e f z) : z=e := by
    have nz : ¬ Origin Q a := fun t => t e k
    exact p.axis_unique (seed_radial p v) (.inl rfl)
      ((p.change ra nz _ _).mp (form_same p (p.symmetric (h.2 a z ra k (chart_seed p v)))
        (p.symmetric k)))
  exact ⟨weak_sketch_iff.mpr p,seed_commute p seed,(contact_iff p).mpr ⟨_,_,ho,add,k⟩⟩

theorem ChartSample.values (h : ChartSample Q e f o) (x y : X) :
    (∃ q t, ReadGram Q e f o (NearForm Q e f o) x y q t ∧
      ∀ u v, ReadGram Q e f o (NearForm Q e f o) x y u v → u=q ∧ v=t) ∧
    ((∃ q t, ReadGram Q e f o (FarForm Q e f o) x y q t) ↔ FreePair Q x y) := by
  have p := h.spine
  have a := h.anchor
  obtain ⟨q,t,m,u⟩ := metric_value p a x y
  have n := read_gram p a (near_form p) x y
  exact ⟨⟨q,t,(n q t).mpr m,fun b c k => u b c ((n b c).mp k)⟩,
    (exists_congr fun b => exists_congr fun c => read_gram p a (far_form p) x y b c).trans
      ((projection_domains p a false x y).1.trans (signed_domains p a x y).2)⟩

#print axioms ChartBase
#print axioms ChartSample
#print axioms ChartTest
#print axioms chart_base
#print axioms chart_entry
#print axioms ChartSample.spine
#print axioms chart_pole
#print axioms ChartSample.anchor
#print axioms chart_center
#print axioms vector_center
#print axioms chart_seed
#print axioms ChartTest.start
#print axioms ChartSample.values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
