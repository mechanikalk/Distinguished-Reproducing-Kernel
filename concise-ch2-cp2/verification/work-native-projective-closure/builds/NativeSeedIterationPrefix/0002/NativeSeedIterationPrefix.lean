import NativeSeedIterationFinite

/-! A path from the origin through a final mark visits only finitely
many sites. If the next unit step returns to the origin these sites
contain every mark, and multiplication by the final mark gives negation. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Opposite)
open Projective (Mark plus times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z j : X} {S : X → Prop}

def SignSplit (Q : X → X → Prop) (e : X) (C : X → Prop) :=
  (∀ x, Mark Q e x → C x ∨ ¬ C x) ∧
  ∀ x y, Mark Q e x → Mark Q e y → x≠y → Projective.opposite Q e x y → (C x ↔ ¬ C y)

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem finite_marks (ho : Origin Q o) (mj : Mark Q e j) (last : plus Q e j e o) :
    ∃ S, FiniteSites S ∧ ∀ x, S x ↔ Mark Q e x := by
  let Prefix := fun a => ∃ T : X → Prop, FiniteSites T ∧ T o ∧ T a ∧
    (∀ b, T b → Mark Q e b) ∧ ∀ b, T b → b=a ∨ ∃ c, T c ∧ plus Q e b e c
  have path : Prefix j := by
    refine mj.induction Prefix ?_ ?_
    · intro a ha
      have eq := h.moves.zero_unique ha ho
      subst a
      refine ⟨_,FiniteSites.empty.insert (x:=o) (fun f => f),.inr rfl,.inr rfl,?_,?_⟩
      · rintro _ (f|rfl)
        · exact False.elim f
        · exact Mark.zero ho
      · exact fun _ g => .inl (g.resolve_left (fun f => f))
    · rintro x y mx ⟨T,ft,to',tx,sub,next⟩ inc
      have old (a) (ha : T a) : a=x ∨ ∃ b, T b ∧ plus Q e a e b := next a ha
      rcases ft.find (fun t => t=y) (fun t ht => h.moves.axis_split h.reflection
        (sub t ht).radial inc.2.2.1) with ⟨_,ty,rfl⟩|new
      · refine ⟨T,ft,to',ty,sub,?_⟩
        intro a ha
        rcases old a ha with rfl|g
        · exact .inr ⟨_,ty,inc⟩
        · exact .inr g
      · refine ⟨_,ft.insert (fun hy => new _ hy rfl),.inl to',.inr rfl,?_,?_⟩
        · rintro a (ha|rfl)
          · exact sub _ ha
          · exact mx.step inc
        · rintro a (ha|rfl)
          · rcases old a ha with rfl|⟨b,hb,s⟩
            · exact .inr ⟨_,.inr rfl,inc⟩
            · exact .inr ⟨b,.inl hb,s⟩
          · exact .inl rfl
  obtain ⟨T,ft,to',tj,sub,next⟩ := path
  refine ⟨T,ft,fun x => ⟨sub _,fun mx => mx.induction T
    (fun a ha => (h.moves.zero_unique ho ha) ▸ to') ?_⟩⟩
  intro a b _ ta s
  have follow : ∃ c, T c ∧ plus Q e a e c := by
    rcases next a ta with eq|hit
    · exact ⟨_,to',eq.symm ▸ last⟩
    · exact hit
  obtain ⟨_,tc,t⟩ := follow
  exact h.moves.single ho ((h.plus_iff _ _ _).mp t) ((h.plus_iff _ _ _).mp s) ▸ tc

theorem signs (ho : Origin Q o) (fin : FiniteSites S) (all : ∀ x, S x ↔ Mark Q e x) :
    ∃ C, SignSplit Q e C ∧ C o := by
  let E := fun x y => x≠y ∧ Projective.opposite Q e x y
  have test (x y) (sx : S x) (sy : S y) : E x y ∨ ¬ E x y := by
    have rx := ((all x).mp sx).radial
    have ry := ((all y).mp sy).radial
    rcases h.moves.axis_split h.reflection rx ry with eq|ne
    · exact .inr fun g => g.1 eq
    obtain ⟨z,rz,op,unique⟩ := h.ring.opposite x rx
    rcases h.moves.axis_split h.reflection rz ry with eq|nz
    · exact .inl ⟨ne,eq ▸ op⟩
    · exact .inr fun g => nz (unique _ g.2).symm
  have reverse : ∀ x y, E x y → E y x := by
    rintro x y ⟨ne,u,hu,add⟩
    exact ⟨Ne.symm ne,u,hu,(h.ring.commutative _ _ _ add.1 add.2.1).1.mp add⟩
  have single : ∀ x y z, E x y → E x z → y=z := by
    intro x y z hy hz
    obtain ⟨_,_,one⟩ := id hy.2
    obtain ⟨_,_,_,eq⟩ := h.ring.opposite x one.1
    exact (eq _ hy.2).trans (eq _ hz.2).symm
  obtain ⟨C,decideC,pair⟩ := fin.colour E test reverse (fun _ g => g.1 rfl) single
  have dec (x) (mx : Mark Q e x) := decideC x ((all x).mpr mx)
  have sep : SignSplit Q e C :=
    ⟨dec,fun _ _ mx my ne op => pair _ _ ((all _).mpr mx) ((all _).mpr my) ⟨ne,op⟩⟩
  rcases dec o (Mark.zero ho) with g|g
  · exact ⟨C,sep,g⟩
  refine ⟨fun x => ¬ C x,⟨fun x mx => (dec x mx).elim
    (fun c => .inr (fun no => no c)) Or.inl,?_⟩,g⟩
  exact fun _ _ mx my ne op => not_congr (sep.2 _ _ mx my ne op)

theorem mark_neg (ho : Origin Q o) (mj : Mark Q e j) (last : plus Q e j e o)
    (mx : Mark Q e x) (op : Projective.opposite Q e x y) : Mark Q e y := by
  obtain ⟨_,_,mul,_⟩ := h.ring.times _ _ mx.radial mj.radial
  have neg : Opposite Q e f e j :=
    ⟨o,ho,h.moves.commute ho ((h.plus_iff _ _ _).mp last)⟩
  have opp := h.moves.mul_neg_one h.reflection h.projection neg ((h.times_iff _ _ _).mp mul)
  obtain ⟨_,_,_,eq⟩ := h.ring.opposite x mx.radial
  exact ((eq _ ((h.opposite_iff _ _).mpr opp)).trans (eq _ op).symm) ▸ h.mark_mul mx mj mul

#print axioms finite_marks
#print axioms signs
#print axioms mark_neg
end ReciprocalPanel
#print axioms SignSplit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
