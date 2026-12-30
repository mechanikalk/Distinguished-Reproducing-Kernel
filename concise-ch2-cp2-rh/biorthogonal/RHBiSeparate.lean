import RHBiWitness


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- Separation by a vector of the full span. Intermediate spans may be
    degenerate. Eliminate the last constraint on both slots of the pairing. -/
theorem bi_separate (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) (ind : BiIndependent Q e o I Y)
    (part : IndexSum Q o J G) (sub : ∀ j, J j → I j)
    (ha : PacketSpan Q e o I Y A) (out : ¬ PacketSpan Q e o J Y A) :
    ∃ B, PacketSpan Q e o I Y B ∧ hs_form Q e o sign B A e ∧
      ∀ j, J j → hs_form Q e o sign B (Y j) o := by
  refine part (fun S _ => (∀ j, S j → I j) → ∀ A, PacketSpan Q e o I Y A →
    (¬ PacketSpan Q e o S Y A) → ∃ B, PacketSpan Q e o I Y B ∧ hs_form Q e o sign B A e ∧
    ∀ j, S j → hs_form Q e o sign B (Y j) o) ?_ ?_ sub A ha out
  · intro _ A h ne
    obtain ⟨B,m,eq⟩ := bi_unit w sum ry nr h (fun z => ne (fun _ start _ _ _ move =>
      move (o,o) A start (am_rev z.1) (am_rev z.2)))
    exact ⟨B,m,eq,fun _ hj => hj.elim⟩
  intro S F i ih fresh all A h ne
  have mem := all i (.inr rfl)
  have small := ih (fun j hj => all j (.inl hj))
  have outside : ¬ PacketSpan Q e o S Y (Y i) := by
    intro old
    exact ind i mem (bi_sub (fun j hj =>
      ⟨all j (.inl hj),fun eq => fresh (eq ▸ hj)⟩) old)
  obtain ⟨N,hn,unit,quiet⟩ := small (Y i) (bi_col mem) outside
  obtain ⟨k,U,V,m,p,q,hv,vn⟩ := bi_remove w h (bi_col mem) (bi_axis w ry h)
    (hs_swap w unit am_star_one)
  have off : ¬ PacketSpan Q e o S Y V := fun c =>
    ne (bi_add (bi_scale (bi_col (.inr rfl)) m) (bi_sub (fun _ sj => .inl sj) c) p q)
  obtain ⟨C,hc,cv,other⟩ := small V hv off
  obtain ⟨l,T,B,n,r,s,hb,bi⟩ := bi_remove w hc hn (bi_axis w ry hc) unit
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have tv := hs_first w (hs_swap w vn am_star_zero) n.1 n.2 (am_zero_right w (ad_axis w n.1))
  have bv := hs_minus_left w cv tv r s (zero e).1
  obtain ⟨u,ru,ku,_⟩ := am_star_total w (ad_axis w m.1)
  have bu : hs_form Q e o sign B U o := hs_second w bi ku m.1 m.2 (am_zero_right w ru)
  refine ⟨B,hb,hs_add_right w (T:=B) (U:=U) (V:=V) bu bv p q (zero e).1,?_⟩
  rintro j (sj|rfl)
  · have tj := hs_first w (quiet j sj) n.1 n.2 (am_zero_right w (ad_axis w n.1))
    exact hs_minus_left w (other j sj) tj r s (zero o).1
  exact bi

/-- Delete one label constructively. Keep the actual residual enumeration
    and compare membership pointwise, so no function equality is required. -/
theorem bi_delete (sum : IndexSum Q o I H) (hi : I α) :
    ∃ J G, IndexSum Q o J G ∧ ∀ j, J j ↔ I j ∧ j ≠ α := by
  refine sum (fun S F => IndexSum Q o S F ∧
    (S α → ∃ J G, IndexSum Q o J G ∧ ∀ j, J j ↔ S j ∧ j ≠ α))
    ⟨index_empty,fun h => h.elim⟩ ?_ |>.2 hi
  intro S F i ih fresh
  refine ⟨index_next ih.1 fresh,?_⟩
  rintro (old|rfl)
  · obtain ⟨J,G,part,eq⟩ := ih.2 old
    have ne : i ≠ α := fun h => fresh (h.symm ▸ old)
    refine ⟨_,_,index_next part (fun ji => fresh ((eq i).mp ji).1),?_⟩
    intro j
    constructor
    · rintro (hj|rfl)
      · exact ⟨.inl ((eq j).mp hj).1,((eq j).mp hj).2⟩
      exact ⟨.inr rfl,ne⟩
    rintro ⟨sj|ji,nj⟩
    · exact .inl ((eq j).mpr ⟨sj,nj⟩)
    exact .inr ji
  refine ⟨S,F,ih.1,?_⟩
  intro j
  exact ⟨fun hj => ⟨.inl hj,fun eq => fresh (eq ▸ hj)⟩,
    fun h => h.1.resolve_right h.2⟩

theorem bi_exists (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) (ind : BiIndependent Q e o I Y) (hi : I α) :
    ∃ A, BiDual Q e o sign I Y α A := by
  obtain ⟨J,G,part,eq⟩ := bi_delete sum hi
  obtain ⟨A,ha,u,z⟩ := bi_separate w sum ry nr ind part
    (fun j hj => ((eq j).mp hj).1) (bi_col hi)
    (fun h => ind α hi (bi_sub (fun j => (eq j).mp) h))
  exact ⟨A,ha,u,fun j hj ne => z j ((eq j).mpr ⟨hj,ne⟩)⟩

#print axioms bi_separate
#print axioms bi_delete
#print axioms bi_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
