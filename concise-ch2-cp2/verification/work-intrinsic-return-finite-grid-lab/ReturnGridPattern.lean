import Init

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid

variable {X Y : Type}

/-- A line through direction u and three named points, missing the other direction. -/
def parallel (P : X → X → Prop) (u v a b c : X) : Prop :=
  ∃ l, P u l ∧ ¬ P v l ∧ P a l ∧ P b l ∧ P c l

/-- Finite configuration. The first twelve points are the directions, the
origin, unit corner, intercept, shifted corner, diagonal direction and the
five points that successively transfer the prospective root and its square.
The six named lines are the two coordinate axes, the line at infinity,
the diagonal, its translate, and the line of the prospective multiplier. -/
def test (P : X → X → Prop) : Prop :=
  ∃ X Y O U E B T R A S C W x y z d g m,
    (¬ P X x ∧ P X y ∧ P X z) ∧ (P Y x ∧ ¬ P Y y ∧ P Y z) ∧
    (P O x ∧ P O y ∧ ¬ P O z) ∧
    (¬ P U z ∧ ¬ P E z ∧ ¬ P B z ∧ ¬ P R z ∧ ¬ P A z ∧ ¬ P S z ∧ ¬ P C z ∧ ¬ P W z) ∧
    (¬ P U y ∧ P E x ∧ ¬ P T x ∧ P T z) ∧
    (¬ P Y d ∧ P O d ∧ P U d ∧ P A d ∧ P C d ∧ P T d) ∧
    (¬ P Y g ∧ P T g ∧ P E g ∧ P B g) ∧
    (¬ P Y m ∧ P O m ∧ P R m ∧ P S m ∧ P W m) ∧
    parallel P Y X U B R ∧ parallel P X Y U E E ∧
    parallel P X Y R A A ∧ parallel P Y X A S S ∧
    parallel P X Y S C C ∧ parallel P Y X C W W ∧ parallel P X Y W B B

theorem parallel_carry {P : X → X → Prop} {Q : Y → Y → Prop} {G : X → Y → Prop}
    (total : ∀ a, ∃ b, G a b) (eq : ∀ {a b c d}, G a c → G b d → (P a b ↔ Q c d))
    {u v a b c : X} {U V A B C : Y} (hu : G u U) (hv : G v V)
    (ha : G a A) (hb : G b B) (hc : G c C)
    (w : parallel P u v a b c) : parallel Q U V A B C := by
  obtain ⟨l,hl,hv',h1,h2,h3⟩ := w
  obtain ⟨j,hj⟩ := total l
  exact ⟨j,(eq hu hj).mp hl,fun z => hv' ((eq hv hj).mpr z),
    (eq ha hj).mp h1,(eq hb hj).mp h2,(eq hc hj).mp h3⟩

/-- The target need only receive the source labels. No inverse map or
surjectivity, uniqueness or preservation of axis data is used. -/
theorem transfer {P : X → X → Prop} {Q : Y → Y → Prop} {G : X → Y → Prop}
    (total : ∀ a, ∃ b, G a b) (eq : ∀ {a b c d}, G a c → G b d → (P a b ↔ Q c d))
    (h : test P) : test Q := by
  obtain ⟨u,v,o,i,e,b,t,r,a,s,c,w,x,y,z,d,g,m,
    ⟨p1,p2,p3⟩,⟨p4,p5,p6⟩,⟨p7,p8,p9⟩,
    ⟨p10,p11,p12,p13,p14,p15,p16,p17⟩,⟨p18,p19,p20,p21⟩,
    ⟨p22,p23,p24,p25,p26,p27⟩,⟨p28,p29,p30,p31⟩,⟨p32,p33,p34,p35,p36⟩,
    a1,a2,a3,a4,a5,a6,a7⟩ := h
  obtain ⟨U,hu⟩ := total u
  obtain ⟨V,hv⟩ := total v
  obtain ⟨O,ho⟩ := total o
  obtain ⟨I,hi⟩ := total i
  obtain ⟨E,he⟩ := total e
  obtain ⟨B,hb⟩ := total b
  obtain ⟨T,ht⟩ := total t
  obtain ⟨R,hr⟩ := total r
  obtain ⟨A,ha⟩ := total a
  obtain ⟨S,hs⟩ := total s
  obtain ⟨C,hc⟩ := total c
  obtain ⟨W,hw⟩ := total w
  obtain ⟨X,hx⟩ := total x
  obtain ⟨Y,hy⟩ := total y
  obtain ⟨Z,hz⟩ := total z
  obtain ⟨D,hd⟩ := total d
  obtain ⟨G,hg⟩ := total g
  obtain ⟨M,hm⟩ := total m
  exact ⟨U,V,O,I,E,B,T,R,A,S,C,W,X,Y,Z,D,G,M,
    ⟨fun q => p1 ((eq hu hx).mpr q),(eq hu hy).mp p2,(eq hu hz).mp p3⟩,
    ⟨(eq hv hx).mp p4,fun q => p5 ((eq hv hy).mpr q),(eq hv hz).mp p6⟩,
    ⟨(eq ho hx).mp p7,(eq ho hy).mp p8,fun q => p9 ((eq ho hz).mpr q)⟩,
    ⟨fun q => p10 ((eq hi hz).mpr q),fun q => p11 ((eq he hz).mpr q),fun q => p12 ((eq hb hz).mpr q),fun q => p13 ((eq hr hz).mpr q),fun q => p14 ((eq ha hz).mpr q),fun q => p15 ((eq hs hz).mpr q),fun q => p16 ((eq hc hz).mpr q),fun q => p17 ((eq hw hz).mpr q)⟩,
    ⟨fun q => p18 ((eq hi hy).mpr q),(eq he hx).mp p19,fun q => p20 ((eq ht hx).mpr q),(eq ht hz).mp p21⟩,
    ⟨fun q => p22 ((eq hv hd).mpr q),(eq ho hd).mp p23,(eq hi hd).mp p24,(eq ha hd).mp p25,(eq hc hd).mp p26,(eq ht hd).mp p27⟩,
    ⟨fun q => p28 ((eq hv hg).mpr q),(eq ht hg).mp p29,(eq he hg).mp p30,(eq hb hg).mp p31⟩,
    ⟨fun q => p32 ((eq hv hm).mpr q),(eq ho hm).mp p33,(eq hr hm).mp p34,(eq hs hm).mp p35,(eq hw hm).mp p36⟩,
    parallel_carry total eq hv hu hi hb hr a1, parallel_carry total eq hu hv hi he he a2,
    parallel_carry total eq hu hv hr ha ha a3, parallel_carry total eq hv hu ha hs hs a4,
    parallel_carry total eq hu hv hs hc hc a5, parallel_carry total eq hv hu hc hw hw a6,
    parallel_carry total eq hu hv hw hb hb a7⟩

#print axioms parallel
#print axioms test
#print axioms parallel_carry
#print axioms transfer
end Concise.FiniteGrid
