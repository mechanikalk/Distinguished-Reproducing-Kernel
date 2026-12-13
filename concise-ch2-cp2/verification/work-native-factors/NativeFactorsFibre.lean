import NativeRechartDual

/-! A single probe meeting every label at one occupied cell detects commutation.
The label action is by right multiplication, so the propagation proof needs no commutation. -/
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

def ReadsOne (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∃ x y k, Radial Q e k ∧ (∃ a, K x y a) ∧ ∀ z, K x y z → Q k z

def CommonProbe (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∃ x y k, (∃ a, K x y a) ∧ ∀ z, K x y z → Q k z

theorem ReadsOne.common (u : ReadsOne Q e K) : CommonProbe Q K := by
  obtain ⟨x,y,k,_,a,t⟩ := u
  exact ⟨x,y,k,a,t⟩

theorem fibre_action (p : Spine Q e f o) (seed : GeneratedPair Q e f e f z)
    (t : GeneratedPair Q e f x y a) :
    ∃ b, GeneratedPair Q e f x y b ∧ Times Q e f a z b := by
  have g := generated_stable Q e f
  refine t (fun u v r => ∃ b, GeneratedPair Q e f u v b ∧ Times Q e f r z b)
    ⟨⟨z,seed,p.unit_left (seed_radial p seed)⟩,?_,?_,?_,?_⟩
  · rintro _ _ _ _ _ _ ⟨b,k,m⟩ col sc
    obtain ⟨_,sb⟩ := scale_full p sc.1 b
    exact ⟨_,g.first k col sb,p.associate (scaled_value p (product_axes m).1 sc) m
      (scaled_value p (product_axis m) sb)⟩
  · rintro _ _ _ _ _ _ ⟨b,k,m⟩ col sc
    obtain ⟨_,sb⟩ := scale_full p sc.1 b
    exact ⟨_,g.second k col sb,p.associate (scaled_value p (product_axes m).1 sc) m
      (scaled_value p (product_axis m) sb)⟩
  · rintro _ _ _ _ ⟨b,k,m⟩ col
    exact ⟨b,g.left k col,m⟩
  · rintro _ _ _ _ ⟨b,k,m⟩ col
    exact ⟨b,g.right k col,m⟩

theorem volume_action (p : Spine Q e f o) (seed : GeneratedPair Q e f e f z)
    (t : ChartVolume Q e f o x y a) :
    ∃ b, ChartVolume Q e f o x y b ∧ Times Q e f a z b := by
  rcases t with ⟨⟨n,j⟩|⟨u,s,r,h,l,k,j⟩,m⟩
  · obtain ⟨_,g,ab⟩ := fibre_action p seed ((exterior_iff p _ _ _).mp j)
    exact ⟨_,⟨.inl ⟨n,(exterior_iff p _ _ _).mpr g⟩,m⟩,ab⟩
  obtain ⟨_,g,ab⟩ := fibre_action p seed ((exterior_iff p _ _ _).mp j)
  exact ⟨_,⟨.inr ⟨u,s,r,h,l,k,(exterior_iff p _ _ _).mpr g⟩,m⟩,ab⟩

theorem fibre_commute (p : Spine Q e f o) (u : CommonProbe Q (ChartVolume Q e f o)) :
    Commute Q := by
  obtain ⟨x,y,k,⟨a,h⟩,hit⟩ := u
  obtain ⟨j,rj,s⟩ := p.read k
  apply seed_commute p
  intro z seed
  obtain ⟨b,t,ab⟩ := volume_action p seed h
  have ra := (product_axes ab).1
  have rb := product_axis ab
  have ja := (s a ra).mpr (hit a h)
  have jb := (s b rb).mpr (hit b t)
  have nj : ¬ Origin Q j := fun n => n _ ja
  have na : ¬ Origin Q a := fun n => n _ (p.symmetric ja)
  have eq := p.axis_unique rb ra
    ((p.change rj nj _ _).mp (form_same p (p.symmetric jb) (p.symmetric ja)))
  exact cancel_factor p.incidence.rays na (eq ▸ ab) (p.unit_right ra)

theorem fibre_start (h : ChartSample Q e f o) (u : ReadsOne Q e (ChartVolume Q e f o)) :
    Start Q e f o := by
  obtain ⟨_,_,ho,_,add,k⟩ := h.anchor
  exact ⟨weak_sketch_iff.mpr h.spine,fibre_commute h.spine u.common,
    (contact_iff h.spine).mpr ⟨_,_,ho,add,k⟩⟩

theorem start_fibre (s : Start Q e f o) : ReadsOne Q e (ChartVolume Q e f o) := by
  have p := s.1.spine
  obtain ⟨_,k,_,rk,_,hit⟩ := s.from_contact
  have v := (compact_at_origin p o).1
  refine ⟨o,o,k,rk,⟨e,(chart_dual s _ _ _).mpr v⟩,?_⟩
  intro z h
  exact (compact_single p ((chart_dual s _ _ _).mp h) v).symm ▸ hit

#print axioms ReadsOne
#print axioms CommonProbe
#print axioms ReadsOne.common
#print axioms fibre_action
#print axioms volume_action
#print axioms fibre_commute
#print axioms fibre_start
#print axioms start_fibre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
