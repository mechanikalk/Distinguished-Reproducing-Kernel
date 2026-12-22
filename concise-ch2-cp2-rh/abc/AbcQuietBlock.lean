import AbcQuietDecide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k N Y I V t u : X}

/-- Search first within a row and then for a row without a hit.
    The second alternative retains a witness in each row. -/
theorem abc_quiet_rows (w : rw_marked Q e o f M D P)
    (hI : rc_count Q e o I) (hV : rc_count Q e o V) (R : X → X → Prop)
    (test : ∀ i j, rc_count Q e o i → rc_count Q e o j → R i j ∨ ¬ R i j)
    (move : ∀ i j a b, SameRow Q i a → SameRow Q j b → R i j → R a b) :
    (∃ i, rc_count Q e o i ∧ Smaller Q e o i V ∧
      ¬ ∃ j, rc_count Q e o j ∧ Smaller Q e o j I ∧ R i j) ∨
    ∀ i, rc_count Q e o i → Smaller Q e o i V →
      ∃ j, rc_count Q e o j ∧ Smaller Q e o j I ∧ R i j := by
  let hit := fun i => ∃ j, rc_count Q e o j ∧ Smaller Q e o j I ∧ R i j
  have check : ∀ i, rc_count Q e o i → hit i ∨ ¬ hit i := by
    intro i hi
    rcases abc_quiet_scan w (R i) (fun j => test i j hi)
      (fun j b _ _ jb => move i j i b am_refl jb) hI with yes|no
    · exact .inl yes
    exact .inr (fun ⟨j,hj,jI,r⟩ => no j hj jI r)
  have empty : ∀ i, rc_count Q e o i → (¬ hit i) ∨ ¬ (¬ hit i) := by
    intro i hi
    rcases check i hi with yes|no
    · exact .inr (fun n => n yes)
    exact .inl no
  have carry : ∀ i a, rc_count Q e o i → rc_count Q e o a → SameRow Q i a →
      (¬ hit i) → ¬ hit a := by
    rintro i a _ _ ia no ⟨j,hj,jI,r⟩
    exact no ⟨j,hj,jI,move a j i j (am_rev ia) am_refl r⟩
  rcases abc_quiet_scan w (fun i => ¬ hit i) empty carry hV with found|none
  · exact .inl found
  exact .inr (fun i hi iV => (check i hi).resolve_right (none i hi iV))

/-- An early height in every block would code every block index.
    Subtract the common offset and read the two packed indices to
    recover the block from the height. -/
theorem abc_quiet_block (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hX : rc_count Q e o N) (XX : IntrinsicSum Q N N Y)
    (hI : rc_count Q e o I) (hV : rc_count Q e o V) (IV : am_mul Q e o I V t)
    (tX : Smaller Q e o t N) (hu : rc_count Q e o u) (uV : Smaller Q e o u V)
    (codes : AbcSmoothCodes Q e o u (fun c => AbcEarlyHeight Q e o k c ∧ Within Q e o c Y)) :
    ∃ p q, rc_count Q e o p ∧ Within Q e o N p ∧ IntrinsicSum Q p I q ∧
      Within Q e o q Y ∧ ∀ c, rc_count Q e o c → Within Q e o p c → Smaller Q e o c q →
        ¬ AbcEarlyHeight Q e o k c := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  let R := fun i j => ∃ a b c, am_mul Q e o I i a ∧ IntrinsicSum Q a j b ∧
    IntrinsicSum Q N b c ∧ AbcEarlyHeight Q e o k c
  have test : ∀ i j, rc_count Q e o i → rc_count Q e o j → R i j ∨ ¬ R i j := by
    intro i j hi hj
    obtain ⟨a,ha,Ii⟩ := cd_mul w hI hi
    obtain ⟨b,aj⟩ := plus a j
    obtain ⟨c,Nb⟩ := plus N b
    have hc := count_add w hX (count_add w ha hj aj) Nb
    rcases abc_quiet_decide w hk hc with pick|miss
    · exact .inl ⟨a,b,c,Ii,aj,Nb,pick⟩
    right
    rintro ⟨d,l,m,Id,dj,Nl,pick⟩
    have da := am_congr w Id Ii am_refl am_refl
    have lb := g.single ((ag_rows w da am_refl am_refl).mp dj) aj
    have mc := g.single ((ag_rows w am_refl lb am_refl).mp Nl) Nb
    exact miss (abc_quiet_move w (count_move w hc (am_rev mc)) hc mc pick)
  have move : ∀ i j a b, SameRow Q i a → SameRow Q j b → R i j → R a b := by
    rintro i j a b ia jb ⟨d,l,c,Ii,dj,Nl,pick⟩
    exact ⟨d,l,c,am_move w Ii am_refl ia am_refl,(ag_rows w am_refl jb am_refl).mp dj,Nl,pick⟩
  obtain ⟨r,hr,_,tr⟩ := tX
  have lift : ∀ b c, Within Q e o b t → IntrinsicSum Q N b c → Within Q e o c Y := by
    intro b c bt Nb
    obtain ⟨d,hd,bd⟩ := within_trans w bt ⟨r,hr,tr⟩
    exact ⟨d,hd,an_swap w (az_rotate w (an_swap w bd) (an_swap w Nb) XX)⟩
  rcases abc_quiet_rows w hI hV R test move with ⟨i,hi,⟨d,hd,nd,id'⟩,quiet⟩|all
  · obtain ⟨a,ha,Ii⟩ := cd_mul w hI hi
    obtain ⟨p,Na⟩ := plus N a
    obtain ⟨q,pI⟩ := plus p I
    obtain ⟨l,hl,le⟩ := (rc_cases hd).resolve_left nd
    obtain ⟨m,ie⟩ := plus i e
    have mV : Within Q e o m V :=
      ⟨l,hl,an_swap w (az_rotate w le (an_swap w ie) (an_swap w id'))⟩
    obtain ⟨b,_,Im⟩ := cd_mul w hI (rc_succ hi ie)
    have aI := ag_distrib w ie Ii (am_one_right w (cd_axis w hI)) Im
    have bt := abc_mul_mono w hI hV (abc_within_self w I) mV Im IV
    refine ⟨p,q,count_add w hX ha Na,⟨a,ha,Na⟩,pI,lift b q bt (az_rotate w Na aI pI),?_⟩
    rintro c _ ⟨j,hj,pj⟩ ⟨h,hh,nh,ch⟩ pick
    obtain ⟨s,jh⟩ := plus j h
    have sI := g.cancel (az_rotate w pj jh ch) pI am_refl
    obtain ⟨v,aj⟩ := plus a j
    exact quiet ⟨j,hj,⟨h,hh,nh,(ag_rows w am_refl am_refl sI).mp jh⟩,
      a,v,c,Ii,aj,az_rotate w Na aj pj,pick⟩
  obtain ⟨A,cover,read⟩ := codes
  refine (read_no_back w uV (abc_pigeon w (R := fun i x => ∃ j a b c,
    rc_count Q e o i ∧ rc_count Q e o j ∧ Smaller Q e o j I ∧ am_mul Q e o I i a ∧
      IntrinsicSum Q a j b ∧ IntrinsicSum Q N b c ∧ A c x) hV hu ?_ ?_)).elim
  · intro i hi iV
    obtain ⟨j,hj,jI,a,b,c,Ii,aj,Nb,pick⟩ := all i hi iV
    obtain ⟨d,hd,_,bd⟩ := abc_smooth_pack w hi iV hj jI hI IV Ii aj
    obtain ⟨x,hx,xu,cx⟩ := cover c ⟨pick,lift b c ⟨d,hd,bd⟩ Nb⟩
    exact ⟨x,hx,xu,j,a,b,c,hi,hj,jI,Ii,aj,Nb,cx⟩
  rintro i l x y ⟨j,a,b,c,hi,hj,jI,Ii,aj,Nb,cx⟩ ⟨m,d,s,v,hl,hm,mI,Il,dm,Ns,vy⟩ xy
  have bs := g.cancel Nb Ns (read c v x y cx vy xy)
  exact (abc_smooth_unpack w hi hj jI hl hm mI Ii aj Il dm bs).1

#print axioms abc_quiet_rows
#print axioms abc_quiet_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
