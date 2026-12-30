"""Offline proof and input controls for the two count comparisons."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import check_op as audit
from test_counts import LockedBoundary, read_kernel


class SupplierBoundary(unittest.TestCase):
    def test_changed_claims(self):
        source = (audit.HERE / "OPReturn.lean").read_text()
        audit.public_claims(source)
        for original, changed in (
                ("CountDvd Q e o g z ↔ SameRow Q k e", "CountDvd Q e o g z ↔ SameRow Q k d"),
                ("SameRow Q w' v ∧ SameRow Q b a ∧ SameRow Q r n", "SameRow Q w' v ∧ SameRow Q b a"),
                ("CountGCD Q e o z u v ∧ am_mul Q e o a v u", "CountGCD Q e o m u v ∧ am_mul Q e o a v u"),
                ("am_mul Q e o a m n ∧ Smaller Q e o m n", "am_mul Q e o a m n ∧ Within Q e o m n"),
                ("(¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x", "∃ x, am_mul Q e o q g x"),
                ("(¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s) ↔",
                 "(¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s) →"),
                ("am_mul Q e o m j v → Within Q e o i v", "am_mul Q e o m j v → Within Q e o v i"),
                ("IntrinsicSum Q x t n ∧ IntrinsicSum Q y e g", "IntrinsicSum Q x t n ∧ IntrinsicSum Q y d g"),
                ("IntrinsicSum Q t t h → Within Q e o h m", "IntrinsicSum Q t t h → Within Q e o t m"),
                ("OPSeparate Q e o i x z m ∧", "OPSeparate Q e o i x z x ∧"),
                ("CongruentCount Q e o m x a ∧", "CongruentCount Q e o m x m ∧"),
                ("IntrinsicSum Q u g z → ¬ TurnRoot Q e o z", "IntrinsicSum Q u g z → TurnRoot Q e o z"),
                ("OPSupply Q e o n r z →", "OPSupply Q e o n r y →"),
                ("(¬ SameRow Q q r) → am_mul Q e o x y u", "am_mul Q e o x y u"),
                ("∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n) ∧",
                 "∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p t a ∧ CountDvd Q e o a n) ∧"),
                ("Within Q e o h i → IntrinsicSum Q u g c", "Within Q e o i h → IntrinsicSum Q u g c"),
                ("IntrinsicSum Q u g c → IntrinsicSum Q c e s", "IntrinsicSum Q u g c → IntrinsicSum Q c d s"),
                ("Within Q e o x z → Within Q e o x j →", "Within Q e o x z →"),
                ("(¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y r)", "(¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y x)"),
                ("CountDvd Q e o r v ↔ ¬ CountDvd Q e o q u", "CountDvd Q e o q v ↔ ¬ CountDvd Q e o q u"),
                ("CountDvd Q e o q b ↔ CountDvd Q e o d j", "CountDvd Q e o q b ↔ CountDvd Q e o d k"),
                ("IntrinsicSum Q k e m → CountDvd Q e o x m", "IntrinsicSum Q k e m → CountDvd Q e o x k"),
                ("am_mul Q e o q v b ∧ ¬ CountDvd Q e o q v", "am_mul Q e o q v b ∧ CountDvd Q e o q v"),
                ("CountDvd Q e o q m ∧ Within Q e o l k", "CountDvd Q e o q m ∧ Within Q e o t k"),
                ("(¬ SameRow Q z q) ∧ ¬ SameRow Q z r", "(¬ SameRow Q z q) ∧ ¬ SameRow Q z p"),
                ("CountPrime Q e o z ∧ CountDvd Q e o z n", "CountPrime Q e o z ∧ CountDvd Q e o z s"),
                ("IntrinsicSum Q y x j ∧", "IntrinsicSum Q y y j ∧"),
                ("Within Q e o y z) ∧", "Within Q e o x z) ∧"),
                ("Within Q e o x b → am_mul Q e o x x i", "Within Q e o x a → am_mul Q e o x x i"),
                ("CountCoprime Q e o z s", "CountCoprime Q e o z e"),
                ("CountDvd Q e o q b → SameRow Q q p", "CountDvd Q e o q b → SameRow Q q q"),
                ("CountDvd Q e o t u ↔ CongruentCount Q e o t x e", "CountDvd Q e o t u ↔ CongruentCount Q e o t x d"),
                ("SameRow Q q t ∨ CongruentCount Q e o t q e", "SameRow Q q t ∨ CongruentCount Q e o t q d"),
                ("am_mul Q e o t t a ∧ CountDvd Q e o a n", "am_mul Q e o t e a ∧ CountDvd Q e o a n"),
                ("rpow_at Q e o p l a ∧ CountDvd Q e o a n", "rpow_at Q e o p t a ∧ CountDvd Q e o a n"),
                ("CountDvd Q e o g s ↔ CountDvd Q e o g k", "CountDvd Q e o g s ↔ CountDvd Q e o g y"),
                ("IntrinsicSum Q h k r ∧", "IntrinsicSum Q k k r ∧"),
                ("SameRow Q k d ∨ Within Q e o n k", "SameRow Q k e ∨ Within Q e o n k"),
                ("CongruentCount Q e o q g e ∨ CongruentCount Q e o q g l", "CongruentCount Q e o q g e"),
                ("CongruentCount Q e o q p l ∧ TurnRoot", "CongruentCount Q e o q p e ∧ TurnRoot"),
                ("CountDvd Q e o d k ∧ Within Q e o i k", "CountDvd Q e o d k ∧ Within Q e o g k"),
                ("CountCoprime Q e o b q ∧ ¬ CountDvd Q e o s b", "CountCoprime Q e o b q ∧ CountDvd Q e o s b"),
                ("Smaller Q e o y q ∧ am_mul Q e o y y c", "Smaller Q e o y d ∧ am_mul Q e o y y c"),
                ("CountGCD Q e o s b q) ∧", "CountGCD Q e o s b p) ∧"),
                ("am_mul Q e o u v m ∧ CountDvd Q e o b m", "am_mul Q e o u v m ∧ CountDvd Q e o b u"),
                ("Divides Q e o i h a ↔ CountDvd Q e o q k", "Divides Q e o i h a ↔ CountDvd Q e o p k"),
                ("am_mul Q e o t k j", "am_mul Q e o g k j"),
                ("¬ Within Q e o h j", "Within Q e o h j"),
                ("am_mul Q e o g g r", "am_mul Q e o g h r"),
                ("CountDvd Q e o n b ↔ Divides Q e o i r z", "CountDvd Q e o n b → Divides Q e o i r z"),
                ("am_mul Q e o g h z ∧ (¬ CountPrime", "am_mul Q e o g g z ∧ (¬ CountPrime"),
                ("Within Q e o p m ∧ ((¬", "Within Q e o m p ∧ ((¬"),
                ("CountCoprime Q e o b s", "CountCoprime Q e o b e"),
                ("CountDvd Q e o q b ↔ CountDvd Q e o l j", "CountDvd Q e o q b ↔ CountDvd Q e o d j"),
                ("CongruentCount Q e o q r p", "CongruentCount Q e o q r e"),
                ("CountDvd Q e o q b ↔ CountDvd Q e o q j", "CountDvd Q e o q b → CountDvd Q e o q j"),
                ("DivisorRead Q e o y i v ∧ CountDvd Q e o r v", "DivisorRead Q e o y i v ∧ CountDvd Q e o q v"),
                ("Smaller Q e o m p ∧ Within Q e o p x", "Smaller Q e o m p ∧ Within Q e o p b"),
                ("CountGCD Q e o b r p", "CountGCD Q e o b r q"),
                ("CountCoprime Q e o b q", "CountCoprime Q e o b e"),
                ("CountDvd Q e o r b ↔ SameRow Q q e", "CountDvd Q e o r b → SameRow Q q e"),
                ("CountDvd Q e o p b ↔ CountDvd Q e o p r", "CountDvd Q e o p b → CountDvd Q e o p r"),
                ("IntrinsicSum Q c e r ∧ CountDvd Q e o r b ∧", "IntrinsicSum Q c e r ∧ CountDvd Q e o p b ∧"),
                ("CountDvd Q e o d y ∧ Smaller Q e o y x", "CountDvd Q e o d y ∧ Within Q e o y x"),
                ("CountDvd Q e o d y → Smaller Q e o y x", "Smaller Q e o y x"),
                ("CountDvd Q e o r q ↔ CountDvd Q e o r b", "CountDvd Q e o r q → CountDvd Q e o r b"),
                ("DivisorRead Q e o b c s → ¬ IntrinsicSum", "DivisorRead Q e o b c s → IntrinsicSum"),
                ("CongruentCount Q e o l k e", "CongruentCount Q e o l p e"),
                ("TurnRoot Q e o p", "TurnRoot Q e o n"),
                ("¬ CountDvd Q e o d i) ↔ SameRow", "¬ CountDvd Q e o d i) → SameRow"),
                ("am_mul Q e o r v m", "am_mul Q e o r r m"),
                ("am_mul Q e o y y m", "am_mul Q e o y y n"),
                ("SameRow Q y x) ∧", "SameRow Q x x) ∧"),
                ("Smaller Q e o x p ∧ rc_count", "Within Q e o x p ∧ rc_count"),
                ("CountPrime Q e o b ↔ SameRow Q q e", "CountPrime Q e o b ↔ SameRow Q p e"),
                ("Within Q e o h j", "Within Q e o j h"),
                ("Within Q e o d m", "Within Q e o e m"),
                ("Within Q e o p m", "Within Q e o p x"),
                ("Within Q e o p x", "Smaller Q e o p x"),
                ("CountEven Q e o c", "CountEven Q e o s"),
                ("OPSeparate Q e o i x z m", "OPSeparate Q e o i x z x"),
                ("CountDvd Q e o n d", "CountDvd Q e o d n"),
                ("¬ SameRow Q q p", "SameRow Q q p"),
                ("¬ SameRow Q r q", "¬ SameRow Q r p"),
                ("CountDvd Q e o d u", "CountDvd Q e o p u"),
                ("¬ CountDvd Q e o p b", "CountDvd Q e o p b"),
                ("CountDvd Q e o r n", "CountDvd Q e o q n"),
                ("CountDvd Q e o n m ↔ Divides", "CountDvd Q e o n m → Divides"),
                ("CommonGenerator Q e o i d z g", "CommonGenerator Q e o i d d g"),
                ("IntrinsicSum Q x i z", "IntrinsicSum Q i i z"),
                ("CongruentCount Q e o a v e ↔ CountDvd Q e o b n", "CountDvd Q e o b n"),
                ("am_mul Q e o j j x → CountDvd Q e o m x", "CountDvd Q e o m j"),
                ("→ ¬ SameRow Q u a)", "→ SameRow Q u a)"),
                ("am_mul Q e o a a h →\n      Smaller Q e o h n", "Smaller Q e o a n"),
                ("Smaller Q e o y q ∧ am_mul Q e o y y c", "Smaller Q e o y x ∧ am_mul Q e o y y c"),
                ("IntrinsicSum Q v u x → am_mul Q e o u u h", "IntrinsicSum Q m u x"),
                ("CountDvd Q e o g y ↔ ∃ x a", "CountDvd Q e o g y → ∃ x a"),
                ("Smaller Q e o j q ∧ CountDvd Q e o g y", "CountDvd Q e o g y"),
                ("Smaller Q e o j q ∧ ¬ CountDvd Q e o g y", "Smaller Q e o j q"),
                ("Smaller Q e o p x ∧ CountDvd Q e o p b", "Smaller Q e o x p"),
                ("CountDvd Q e o v a → DivisorRead Q e o a c s", "DivisorRead Q e o a c s"),
                ("CountDvd Q e o b n → SameRow Q j e", "CountDvd Q e o b n → SameRow Q j d"),
                ("SameRow Q m z →\n      DivisorRead Q e o m j u", "DivisorRead Q e o m j u"),
                ("¬ IntrinsicSum Q a a u", "IntrinsicSum Q a a u"),
                ("am_mul Q e o a v u → Within Q e o t v", "am_mul Q e o a v u → Within Q e o d v"),
                ("am_mul Q e o t h y → Smaller Q e o y s", "am_mul Q e o d h y → Smaller Q e o y s"),
                ("¬ am_mul Q e o t a u", "¬ am_mul Q e o d a u"),
                ("Within Q e o g v ∧ ¬ CountDvd Q e o l v", "Within Q e o g v"),
                ("am_mul Q e o g h y → Smaller Q e o y s", "am_mul Q e o t h y → Smaller Q e o y s"),
                ("CountCoprime Q e o q b ∧", "CountCoprime Q e o q q ∧"),
                ("CountMultiplicity Q e o r s d", "CountMultiplicity Q e o r s e"),
                ("Smaller Q e o z q → (CountDvd", "(CountDvd"),
                ("CountDvd Q e o q s ↔ CongruentCount Q e o p y v", "CountDvd Q e o q s"),
                ("OPLiftHit Q e o d h p q y ↔ SameRow Q y v", "OPLiftHit Q e o d h p q y"),
                ("¬ OPLiftHit Q e o d h p q e", "OPLiftHit Q e o d h p q e"),
                ("am_mul Q e o q n s ↔ SameRow Q t b", "am_mul Q e o q n s → SameRow Q t b"),
                ("Divides Q e o i l n ↔ CongruentCount", "Divides Q e o i r n ↔ CongruentCount"),
                ("am_star Q e o i j ∧ IntrinsicSum Q x i u", "SameRow Q i j ∧ IntrinsicSum Q x i u"),
                ("rpow_at Q e o a h m → CongruentCount Q e o p m e", "CongruentCount Q e o p m e"),
                ("CountDvd Q e o v j ∧ CountDvd Q e o d j", "CountDvd Q e o r j ∧ CountDvd Q e o d j"),
                ("¬ am_mul Q e o g a u", "am_mul Q e o g a u"),
                ("am_mul Q e o a v u → Smaller Q e o g v", "am_mul Q e o a v u → Within Q e o g v"),
                ("am_mul Q e o t h y → Smaller Q e o y n", "am_mul Q e o t h y → Smaller Q e o y s"),
                ("SameRow Q a s → IntrinsicSum Q d e p ∨", "IntrinsicSum Q d e p ∨"),
                ("am_mul Q e o d r s → Smaller Q e o a s", "am_mul Q e o d r s → Within Q e o a s"),
                ("am_mul Q e o t t d ∧ am_mul Q e o t d x", "am_mul Q e o t t d ∧ am_mul Q e o t d d"),
                ("am_mul Q e o d r s ∧ Smaller Q e o a s", "am_mul Q e o d r s ∧ Within Q e o a s"),
                ("rpow_at Q e o d k r → rpow_at Q e o a r x", "rpow_at Q e o a r x"),
                ("Smaller Q e o g p ∧ CongruentCount Q e o g p e", "Smaller Q e o g p"),
                ("am_mul Q e o t v y → Smaller Q e o x y", "am_mul Q e o t v y → Within Q e o x y"),
                ("am_mul Q e o a p b → am_mul Q e o t n z", "am_mul Q e o a p b → am_mul Q e o d n z"),
                ("am_mul Q e o t n z → Smaller Q e o b z", "am_mul Q e o t n z → Within Q e o b z"),
                ("am_mul Q e o g r y → Within Q e o y u →", "am_mul Q e o g r y →"),
                ("IntrinsicSum Q u h m → Within Q e o m l →", "IntrinsicSum Q u h m → Within Q e o m m →"),
                ("CongruentCount Q e o d p e → SameRow Q p b", "CongruentCount Q e o d p e → SameRow Q p e"),
                ("SameRow Q p q ∨ (SameRow Q p e ∧ SameRow Q q b)", "SameRow Q p q ∨ SameRow Q p e"),
                ("Smaller Q e o m d ∧ Smaller Q e o d u", "Smaller Q e o m d ∧ Smaller Q e o u d"),
                ("CountDvd Q e o m u ∧\n", "CountDvd Q e o m x ∧\n"),
                ("¬ Within Q e o f' s", "Within Q e o f' s"),
                ("CountCover Q e o p ↔ OPImmediate Q e o a b", "CountCover Q e o p → OPImmediate Q e o a b"),
                ("(¬ CountCover Q e o n)", "CountCover Q e o n"),
                ("Smaller Q e o m q ∧ Smaller Q e o p q", "Smaller Q e o m q"),
                ("CountDvd Q e o q t ∧ CongruentCount Q e o q y z", "CountDvd Q e o q t"),
                ("Within Q e o q a ∧ Smaller Q e o q n", "Smaller Q e o q n"),
                ("CountDvd Q e o p n ∧ Within Q e o s b", "CountDvd Q e o p n"),
                ("OPDivisorCycle Q e o n p →", "OPDivisorCycle Q e o n p ∨"),
                ("am_mul Q e o y n z → Smaller Q e o j z", "am_mul Q e o y n z → Within Q e o j z"),
                ("OPGapState Q e o u v k ↔ OPGapGenerated", "OPGapState Q e o u v k → OPGapGenerated"),
                ("CountCover Q e o n ↔ ¬ OPGapHit", "CountCover Q e o n ↔ OPGapHit"),
                ("CountEven Q e o x ∧ ¬ OPGapHit", "CountEven Q e o x ∧ OPGapHit"),
                ("OPGapClear Q e o m y z ∧", "OPGapClear Q e o m y y ∧"),
                ("OPGapClear Q e o m x z", "OPGapClear Q e o m x x"),
                ("OPExactDonor Q e o r x ∨ OPFreePeriod", "OPExactDonor Q e o r x ∧ OPFreePeriod"),
                ("CongruentCount Q e o r x e ∧ ¬ CongruentCount Q e o t x e",
                 "CongruentCount Q e o r x e ∧ CongruentCount Q e o t x e"),
                ("am_mul Q e o p m n ∧ OPTwoDonors", "am_mul Q e o p m n ∧ OPExactDonor"),
                ("OPFaceRead Q e o i t u q → am_mul Q e o p q n",
                 "OPFaceRead Q e o i z u q → am_mul Q e o p q n"),
                ("OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u q",
                 "OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u p"),
                ("SameRow Q p q ↔ Associate Q e o i u v", "SameRow Q p q → Associate Q e o i u v"),
                ("CountCover Q e o n ↔ OPTwoFaces", "CountCover Q e o n → OPTwoFaces"),
                ("OPFaceCopies Q e o i n k c z t", "OPFaceCopies Q e o i n k c z z"),
                ("OPWeightScan Q e o r x i u → OPScaledCorrection Q e o r t x i u",
                 "OPWeightScan Q e o r x i u → OPScaledCorrection Q e o r t x u i"),
                ("CongruentCount Q e o r i v ∧", "CongruentCount Q e o r u v ∧"),
                ("IntrinsicSum Q i b' z ∧ Within Q e o r b'", "IntrinsicSum Q i b' z ∧ Within Q e o e b'"),
                ("OPWeightScan Q e o r x d u → CountDvd Q e o d l", "OPWeightScan Q e o r x d u → CountDvd Q e o u l"),
                ("Within Q e o l j ∧ Smaller Q e o z r", "Within Q e o d j ∧ Smaller Q e o z r"),
                ("DivisorRead Q e o v c a → Within Q e o a r", "DivisorRead Q e o v c a → Within Q e o e r"),
                ("am_mul Q e o y n z ∧ Smaller Q e o u z", "am_mul Q e o y n z ∧ Within Q e o u z"),
                ("Within Q e o r x → CountDvd Q e o r h", "Within Q e o r x → CountDvd Q e o r y"),
                ("CountCoprime Q e o a p ↔ Smaller Q e o m p", "CountCoprime Q e o a p ↔ Within Q e o m p"),
                ("rc_count Q e o v ∧ OPBandValue Q e o m v", "rc_count Q e o v ∧ OPBandValue Q e o v v"),
                ("CongruentCount Q e o p v e ↔ Smaller Q e o m p", "CongruentCount Q e o p v e → Smaller Q e o m p"),
                ("CongruentCount Q e o p u e ↔ Smaller Q e o n p", "CongruentCount Q e o p v e ↔ Smaller Q e o n p"),
                ("OPBandValue Q e o m v ∧ OPResidueBand Q e o m x", "OPBandValue Q e o m v ∧ OPResidueBand Q e o x x"),
                ("CountMultiplicity Q e o w' x j' ∧ CountMultiplicity Q e o a' x j'",
                 "CountMultiplicity Q e o w' x j' ∧ CountMultiplicity Q e o a' x a'"),
                ("CountDvd Q e o w' i ∧ CountDvd Q e o w' z", "CountDvd Q e o w' i ∧ CountDvd Q e o w' v"),
                ("CongruentCount Q e o i f' e ∧ Smaller Q e o r f'",
                 "CongruentCount Q e o i f' e ∧ Within Q e o r f'"),
                ("∃ v, OPBandProjector Q e o m v", "∃ v, OPBandProjector Q e o v v"),
                ("CountGCD Q e o u n p ∧ CountGCD Q e o v n q", "CountGCD Q e o v n p ∧ CountGCD Q e o u n q"),
                ("(¬ CountDvd Q e o n v) ↔ Smaller Q e o m p", "(¬ CountDvd Q e o n v) ↔ Within Q e o m p"),
                ("(¬ CongruentCount Q e o n u e) ∧ CongruentCount Q e o n v u",
                 "CongruentCount Q e o n u e ∧ CongruentCount Q e o n v u"),
                ("(¬ CountDvd Q e o n v) ↔ CongruentCount Q e o n v e", "(¬ CountDvd Q e o n v) → CongruentCount Q e o n v e"),
                ("Within Q e o m c → OPBandProjector Q e o m v", "Within Q e o m x → OPBandProjector Q e o m v"),
                ("Within Q e o r z ∧ ¬ CongruentCount Q e o z r e",
                 "Within Q e o r z ∧ CongruentCount Q e o z r e"),
                ("(¬ CongruentCount Q e o z r e) → Within Q e o z h", "Within Q e o z h"),
                ("OPExactAt Q e o r x q → Within Q e o q l", "OPExactAt Q e o r x q → Within Q e o q t"),
                ("CountPrime Q e o p → ¬ OPDivisorCycle Q e o n p", "CountPrime Q e o p → OPDivisorCycle Q e o n p"),
                ("am_mul Q e o a p b →\n      Smaller Q e o b s", "am_mul Q e o a p b → Within Q e o b s"),
                ("∃ u, OPBatch Q e o a b n u", "∃ u, OPBatch Q e o b a n u"),
                ("CountDvd Q e o d b → OPBatch Q e o a b n u", "OPBatch Q e o a b n u"),
                ("CountDvd Q e o p g ↔ Smaller Q e o m p", "CountDvd Q e o p g ↔ Within Q e o m p"),
                ("CountDvd Q e o s g ↔ Smaller Q e o m s ∧ CountCover Q e o s",
                 "CountDvd Q e o s g ↔ Smaller Q e o m s"),
                ("∃ y, OPDoubleBand Q e o d n y", "∃ y, OPDoubleBand Q e o n d y"),
                ("OPDoubleBand Q e o d n y → (¬ SameRow Q y e)", "OPDoubleBand Q e o d n y → SameRow Q y e"),
                ("∀ y, OPDoubleBand Q e o d n y → ¬ SameRow Q y e", "∃ y, OPDoubleBand Q e o d n y ∧ ¬ SameRow Q y e"),
                ("CountDvd Q e o s y ↔ Smaller Q e o n x ∧ Within Q e o x z", "CountDvd Q e o s y ↔ Within Q e o n x"),
                ("OPDoubleBand Q e o d k y → CountCoprime Q e o u y", "OPDoubleBand Q e o d k y → CountCoprime Q e o y y"),
                ("OPFirstRow Q e o i x p ∧ ¬ OPColumnReturn Q e i x p",
                 "OPFirstRow Q e o i x p ∧ OPColumnReturn Q e i x p"),
                ("OPFirstRow Q e o j x q → SameRow Q p q", "OPFirstRow Q e o i x q → SameRow Q p q"),
                ("IntrinsicSum Q z d x → Within Q e o x u)",
                 "IntrinsicSum Q z d x → Within Q e o u x)"),
                ("(SameRow Q J D' ∨ SameRow Q J S) ∧ CountDvd Q e o r z",
                 "(SameRow Q J D' ∨ SameRow Q J S) ∧ CountDvd Q e o F z"),
                ("CongruentCount Q e o r E Z → False",
                 "CongruentCount Q e o r E Z → SameRow Q E E"),
                ("am_mul Q e o F a u → (¬ CountDvd Q e o d m) → False",
                 "am_mul Q e o F a u → (¬ CountDvd Q e o d m) → SameRow Q a a"),
                ("Within Q e o M' u ∧ IntrinsicSum Q K K z",
                 "Within Q e o I' u ∧ IntrinsicSum Q K K z"),
                ("IntrinsicSum Q y d g ∧ IntrinsicSum Q g d z ∧",
                 "IntrinsicSum Q y d g ∧ IntrinsicSum Q y d z ∧"),
                ("OPCloseAt Q e o F y p r k ∧ OPCloseAt Q e o F x L s k",
                 "OPCloseAt Q e o F y p r k ∧ OPCloseAt Q e o F x L s s"),
                ("SameRow Q p q ∧ SameRow Q r s ∧ SameRow Q k j",
                 "SameRow Q p q ∧ SameRow Q r s ∧ SameRow Q k k"),
                ("OPShiftEdge Q e o d C x → am_mul Q e o t y v → Smaller Q e o v x",
                 "OPShiftEdge Q e o d C x → am_mul Q e o t y v → Within Q e o v x"),
                ("Within Q e o z x ∧ ((¬ SameRow Q m o) → Smaller Q e o z x)",
                 "Within Q e o z x ∧ ((¬ SameRow Q m o) → Within Q e o z x)"),
                ("Within Q e o j k ∨ Within Q e o p k",
                 "Within Q e o j k ∧ Within Q e o p k"),
                ("IntrinsicSum Q c e n → ∃ x, OPAheadNext Q e o d y n x",
                 "IntrinsicSum Q c e n → ∃ x, OPAheadNext Q e o d y x x"),
                ("OPAheadNext Q e o d y n z → SameRow Q x z",
                 "OPAheadNext Q e o d y n z → SameRow Q x x"),
                ("Smaller Q e o v x ∧ ∃ i, IntrinsicSum Q n n i ∧ IntrinsicSum Q x y i",
                 "Smaller Q e o v x ∧ ∃ i, IntrinsicSum Q n n i ∧ IntrinsicSum Q x x i"),
                ("((¬ CountPrime Q e o n) ↔ Within Q e o x v)",
                 "((¬ CountPrime Q e o n) ↔ Within Q e o v x)"),
                ("OPAheadNext Q e o d y r x ∧ Smaller Q e o v x",
                 "OPAheadNext Q e o d y r x ∧ Smaller Q e o y x"),
                ("IntrinsicSum Q g l m → Within Q e o a m",
                 "IntrinsicSum Q g l m → Within Q e o a g"),
                ("Smaller Q e o m k ∧ am_mul Q e o R k u ∧ am_mul Q e o d x v ∧ Within Q e o u v",
                 "Smaller Q e o m k ∧ am_mul Q e o R k u ∧ am_mul Q e o d x v ∧ Within Q e o v u"),
                ("Within Q e o V r → rc_count Q e o m → am_mul Q e o u m n",
                 "Within Q e o V r → rc_count Q e o m → am_mul Q e o m m n"),
                ("CountDvd Q e o g u ∧ am_mul Q e o m x y ∧",
                 "CountDvd Q e o u g ∧ am_mul Q e o m x y ∧"),
                ("OPMixedRows Q e o r k A u R h M'",
                 "OPMixedRows Q e o r k A u R K M'"),
                ("rpow_at Q e o Y h W → Smaller Q e o W A))",
                 "rpow_at Q e o Y h W → Smaller Q e o W p))"),
                ("am_mul Q e o g l q ∧ Smaller Q e o m l ∧",
                 "am_mul Q e o g l q ∧ Smaller Q e o m q ∧"),
                ("CountGCD Q e o r q g ∧ CountGCD Q e o r n g ∧\n        (∀ i",
                 "CountGCD Q e o r q g ∧ CountGCD Q e o r n r ∧\n        (∀ i"),
                ("∀ a, CountGCD Q e o g h a → CountGCD Q e o q s a",
                 "∀ a, CountGCD Q e o g h a → CountGCD Q e o q s e"),
                ("(¬ CountDvd Q e o r n) ∧ (¬ CountDvd Q e o r b) ∧",
                 "(¬ CountDvd Q e o r n) ∧ CountDvd Q e o r b ∧"),
                ("CountPrime Q e o r ↔ OPExactJoint Q e o d R m y r",
                 "CountPrime Q e o r → OPExactJoint Q e o d R m y r"),
                ("rc_count Q e o m ∧\n        OPExactJoint Q e o d R m y r))",
                 "rc_count Q e o m ∧\n        OPExactJoint Q e o d R m y y))"),
                ("Smaller Q e o y u ∧ IntrinsicSum Q K K z ∧ Smaller Q e o u z",
                 "Smaller Q e o y u ∧ IntrinsicSum Q K K z ∧ Within Q e o u z"),
                ("IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o v b",
                 "IntrinsicSum Q i k j ∧ am_mul Q e o H k v ∧ Smaller Q e o k b"),
                ("am_mul Q e o H x u → IntrinsicSum Q u b v →\n          Smaller Q e o j v",
                 "am_mul Q e o H x u → IntrinsicSum Q u b v →\n          Within Q e o j v"),
                ("Within Q e o z x ∧ CountDvd Q e o b q ∧",
                 "Within Q e o z x ∧ CountDvd Q e o q b ∧"),
                ("CountDvd Q e o p q ∧ CountGCD Q e o b r p ∧",
                 "CountDvd Q e o p q ∧ CountGCD Q e o b r r ∧"),
                ("OPShiftPath Q e o d m y x k ∧ OPShiftNode Q e o d x",
                 "OPShiftPath Q e o d m y x o ∧ OPShiftNode Q e o d x"),
                ("OPShiftPath Q e o d n a z l → SameRow Q x z",
                 "OPShiftPath Q e o d n a z l → SameRow Q x a"),
                ("¬ OPShiftPath Q e o d o y x k",
                 "¬ OPShiftPath Q e o d b y x k"),
                ("Within Q e o j U' ∧ Within Q e o v L",
                 "Within Q e o j u ∧ Within Q e o v L"),
                ("CountDvd Q e o L' a' ∧ Smaller Q e o E L' ∧ Smaller Q e o L' L",
                 "CountDvd Q e o L' a' ∧ Smaller Q e o E L' ∧ Smaller Q e o L L'"),
                ("am_mul Q e o h x' y' ∧ Within Q e o y' k",
                 "am_mul Q e o h x' y' ∧ Within Q e o k y'"),
                ("OPResiduePart Q e o r b ∧ CountDvd Q e o f' u",
                 "OPResiduePart Q e o r b ∧ CountDvd Q e o u f'"),
                ("CountDvd Q e o r g ∧ Smaller Q e o r B",
                 "CountDvd Q e o r g ∧ Smaller Q e o B r"),
                ("OPOrbitLarge Q e o d r C Z I E",
                 "OPOrbitLarge Q e o d r C Z I o"),
                ("am_mul Q e o R y h ∧ Smaller Q e o h x",
                 "am_mul Q e o R y h ∧ Within Q e o h x"),
                ("OPRowProduct Q e o S T z ∧ (∀ p, S p → OPLogMark Q e o d b R Z o Z p q)",
                 "OPRowProduct Q e o S T z ∧ (∀ p, S p → OPLogMark Q e o d b R Z o Z p e)"),
                ("CountGCD Q e o m n c) ∧",
                 "CountGCD Q e o m n t) ∧"),
                ("Smaller Q e o j J ∧ (CountDvd Q e o r q → Within Q e o r H)",
                 "Smaller Q e o j H ∧ (CountDvd Q e o r q → Within Q e o r H)"),
                ("Smaller Q e o b V ∧ Smaller Q e o j J ∧ (CountDvd",
                 "Smaller Q e o b V ∧ Smaller Q e o j K ∧ (CountDvd"),
                ("CountDvd Q e o r q → Smaller Q e o T K ∧ ∃ l n g",
                 "CountDvd Q e o r q → Smaller Q e o T J ∧ ∃ l n g"),
                ("OPFew Q e o n k ∨ ∃ S y",
                 "OPFew Q e o n l ∨ ∃ S y"),
                ("Within Q e o r x ∧ ((¬ SameRow Q n e) → Smaller Q e o r x)",
                 "Within Q e o r x ∧ ((¬ SameRow Q n e) → Smaller Q e o x r)"),
                ("OPFew Q e o n k → Within Q e o n L",
                 "OPFew Q e o n k → Within Q e o L n"),
                ("am_mul Q e o L g y → Within Q e o n y",
                 "am_mul Q e o L g y → Within Q e o y n"),
                ("IntrinsicSum Q k e j → ∃ S y, OPRowProduct Q e o S j y",
                 "IntrinsicSum Q k e j → ∃ S y, OPRowProduct Q e o S k y"),
                ("rpow_at Q e o r i U ∧ ¬ OPFew Q e o C h",
                 "rpow_at Q e o r i U ∧ ¬ OPFew Q e o C g"),
                ("OPFocus Q e o d p m q v W J H",
                 "OPFocus Q e o d p m q v W J h"),
                ("CountDvd Q e o h g ∧ ∀ j, ¬ rpow_at Q e o d j g",
                 "CountDvd Q e o h g ∧ ∀ j, ¬ rpow_at Q e o d j r"),
                ("OPRowProduct Q e o S T z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p q",
                 "OPRowProduct Q e o S T z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p e"),
                ("OPRowProduct Q e o S Y z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p q",
                 "OPRowProduct Q e o S Y z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p e"),
                ("SameRow Q b p ∧ Smaller Q e o h k ∧ IntrinsicSum Q k e L",
                 "SameRow Q b p ∧ Smaller Q e o k h ∧ IntrinsicSum Q k e L"),
                ("am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q u g",
                 "am_mul Q e o A u i ∧ IntrinsicSum Q R R g ∧ am_mul Q e o q e g"),
                ("Within Q e o a t ∧ Within Q e o b t ∧\n        ∃ s, IntrinsicSum Q H b s",
                 "Within Q e o a t ∧ Within Q e o b t ∧\n        ∃ s, IntrinsicSum Q H a s"),
                ("CountDvd Q e o Y z) ∧ CongruentCount Q e o Y s v",
                 "CountDvd Q e o Y z) ∧ CongruentCount Q e o Y s e"),
                ("IntrinsicSum Q H' e i ∧ am_mul Q e o v i j ∧ Within Q e o C j",
                 "IntrinsicSum Q H e i ∧ am_mul Q e o v i j ∧ Within Q e o C j"),
                ("OPResidueBand Q e o V v → OPCapAt Q e o d v D'",
                 "OPResidueBand Q e o V v → OPCapAt Q e o d V D'"),
                ("am_mul Q e o K y z → Smaller Q e o z n",
                 "am_mul Q e o K y z → Within Q e o z n"),
                ("Smaller Q e o b T →\n      ∃ R D' Z, am_mul Q e o W T R",
                 "Smaller Q e o b T →\n      ∃ R D' Z, am_mul Q e o W b R"),
                ("CountGCD Q e o a q c ∧ CountGCD Q e o y q t",
                 "CountGCD Q e o a q c ∧ CountGCD Q e o a q t"),
                ("OPNestRead Q e o d b p e) ↔ ¬ OPSoloWindow Q e o d v S",
                 "OPNestRead Q e o d b p e) ↔ OPSoloWindow Q e o d v S"),
                ("OPNestRead Q e o d b p e) ∨ OPSoloWindow Q e o d V S",
                 "OPNestRead Q e o d b p e) ∨ OPSoloWindow Q e o d W S"),
                ("am_mul Q e o R q z ∧ Within Q e o z x",
                 "am_mul Q e o R q z ∧ Within Q e o z p"),
                ("rpow_at Q e o x q u ∧ rpow_at Q e o x x v",
                 "rpow_at Q e o x e u ∧ rpow_at Q e o x x v"),
                ("rpow_at Q e o d j z ∧ Within Q e o u y ∧ Smaller Q e o v z",
                 "rpow_at Q e o d j z ∧ Within Q e o u y ∧ Smaller Q e o u z"),
                ("CountCoprime Q e o q i) ∧ ¬ OPSoloWindow Q e o d v S",
                 "CountCoprime Q e o q i) ∧ OPSoloWindow Q e o d v S"),
                ("CountDvd Q e o s a → CountDvd Q e o C z → am_mul Q e o v L l",
                 "CountDvd Q e o s a → CountDvd Q e o C z → am_mul Q e o v k l"),
                ("CountDvd Q e o R a → CountDvd Q e o C y",
                 "CountDvd Q e o R a → CountDvd Q e o C z"),
                ("am_mul Q e o u C V ∧ Within Q e o u y",
                 "am_mul Q e o u C V ∧ Within Q e o u z"),
                ("OPShareSource Q e o p m v x ∧ am_mul Q e o t x g",
                 "OPShareSource Q e o p m v x ∧ am_mul Q e o v x g"),
                ("OPClean Q e o q ↔ OPClean Q e o n",
                 "OPClean Q e o q ↔ CountPrime Q e o n"),
                ("OPCleanBad Q e o F k v j p",
                 "OPCleanBad Q e o F k v k p"),
                ("OPClean Q e o q ∧ ∀ c, CountPrime Q e o c",
                 "∀ c, CountPrime Q e o c"),
                ("am_mul Q e o p q n ∧ OPClean Q e o n ∧ (CountPrime Q e o n ↔ SameRow Q q e)",
                 "am_mul Q e o p q n ∧ CountPrime Q e o n"),
                ("IntrinsicSum Q a e n ∧ OPClean Q e o n ∧",
                 "IntrinsicSum Q a e n ∧ CountPrime Q e o n ∧"),
                ("(¬ CountDvd Q e o d u) → CountDvd Q e o F u →",
                 "CountDvd Q e o F u →"),
                ("CountPrime Q e o q ∧ CongruentCount Q e o F q e) ∧\n    (∀ F S I g h q",
                 "CountPrime Q e o q) ∧\n    (∀ F S I g h q"),
                ("CountDvd Q e o I q ∧ CongruentCount Q e o F I e",
                 "CountDvd Q e o F q ∧ CongruentCount Q e o F I e"),
                ("CountMultiplicity Q e o F m H ∧ CountDvd Q e o d H",
                 "CountMultiplicity Q e o F v H ∧ CountDvd Q e o d H"),
                ("DivisorRead Q e o a i z → ¬ CountDvd Q e o F z",
                 "DivisorRead Q e o a i z → ¬ CountDvd Q e o F a"),
                ("((¬ CountDvd Q e o d H) ∨ CountDvd Q e o t L ∨ CountDvd Q e o F L)",
                 "((¬ CountDvd Q e o d H) ∨ CountDvd Q e o t H ∨ CountDvd Q e o F H)"),
                ("CountDvd Q e o Z v ∧ CountDvd Q e o Z m",
                 "CountDvd Q e o F v ∧ CountDvd Q e o F m"),
                ("(¬ CountDvd Q e o t L) ∧ ¬ CountDvd Q e o F L))",
                 "(¬ CountDvd Q e o t L) ∧ ¬ CountDvd Q e o t L))"),
                ("CountDvd Q e o r l → Smaller Q e o r c",
                 "CountDvd Q e o r l → Within Q e o r c"),
                ("CountDvd Q e o u n → CountDvd Q e o u s → False",
                 "CountDvd Q e o r n → CountDvd Q e o u s → False"),
                ("(¬ SameRow Q z y) ∧ IntrinsicSum Q z x m",
                 "(¬ SameRow Q z y) ∧ IntrinsicSum Q z y m"),
                ("OPTrioExact Q e o q a j k r)",
                 "OPTrioExact Q e o q a j j r)"),
                ("((Within Q e o u x ∧ CountDvd Q e o u n) ↔ CountDvd Q e o u q)",
                 "(CountDvd Q e o u n ↔ CountDvd Q e o u q)"),
                ("↔ ¬ OPTrioWindow Q e o d U S",
                 "↔ ¬ OPTrioWindow Q e o d H S"),
                ("Within Q e o y v ∧\n        OPDivisorContact Q e o d b S y",
                 "Within Q e o y v ∧\n        OPDivisorContact Q e o d b S v"),
                ("(∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) ∧ ¬ OPTrioWindow Q e o d v S",
                 "¬ OPTrioWindow Q e o d v S"),
                ("(¬ CountDvd Q e o d J) ∧ IntrinsicSum Q J J L ∧ CountDvd Q e o F J",
                 "IntrinsicSum Q J J L ∧ CountDvd Q e o F L"),
                ("OPFifthBlock Q e o a H ∧", "OPFifthBlock Q e o x H ∧"),
                ("(¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u z) ∧",
                 "(¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u y) ∧"),
                ("OPFifthBlock Q e o a H → CountDvd Q e o q H → (¬ SameRow Q q F) →",
                 "OPFifthBlock Q e o a H → CountDvd Q e o q H →"),
                ("am_mul Q e o R F L → OPFifthBlock Q e o a H",
                 "am_mul Q e o R F L → OPFifthBlock Q e o x H"),
                ("CountDvd Q e o q v ∧ (¬ SameRow Q q F) ∧ CongruentCount Q e o F q e",
                 "CountDvd Q e o q v ∧ (¬ SameRow Q q F) ∧ CongruentCount Q e o F p e"),
                ("am_mul Q e o g a u → False) ∧", "am_mul Q e o g a u → SameRow Q g e) ∧"),
                ("am_mul Q e o a v u → Within Q e o h v", "am_mul Q e o a v u → Within Q e o g v"),
                ("IntrinsicSum Q G e J → DivisorRead Q e o n c s",
                 "IntrinsicSum Q G e J → DivisorRead Q e o n c u"),
                ("OPForkRoot Q e o p z → SameRow Q z x ∨ SameRow Q z y",
                 "OPForkRoot Q e o p z → SameRow Q z x"),
                ("OPForkRoot Q e o p z ∧ CongruentCount Q e o m z x ∧ CongruentCount Q e o n z y",
                 "OPForkRoot Q e o p z ∧ CongruentCount Q e o m z x"),
                ("rpow_at Q e o d h i → ∃ u, OPRowProduct Q e o (OPForkRoot Q e o m) i u",
                 "rpow_at Q e o d h i → ∃ u, OPRowProduct Q e o (OPForkRoot Q e o m) h u"),
                ("(fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i u", "(OPForkRoot Q e o m) i u"),
                ("OPForkRoot Q e o m y → CountDvd Q e o d x → CountDvd Q e o d y →",
                 "OPForkRoot Q e o m y →"),
                ("OPForkHistory Q e o d y n) ∧", "OPForkHistory Q e o d x n) ∧"),
                ("OPRowProduct Q e o R l v ∧\n            (∀ y, R y ↔",
                 "OPRowProduct Q e o R i v ∧\n            (∀ y, R y ↔"),
                ("OPForkHistory Q e o d x n →\n          ¬ OPDistanceContact Q e o d b T R n",
                 "¬ OPDistanceContact Q e o d b T R n"),
                ("OPForkHistory Q e o d x n ∧ OPDistanceContact Q e o d b T R n",
                 "OPForkHistory Q e o d x n ∧ OPDistanceContact Q e o d b T R x"),
                ("OPRowProduct Q e o S l P' ∧ ∀ x, S x → rc_count Q e o x",
                 "OPRowProduct Q e o S H P' ∧ ∀ x, S x → rc_count Q e o x"),
                ("CountDvd Q e o r U → ¬ CongruentCount Q e o t r e",
                 "CountDvd Q e o r U → CongruentCount Q e o t r e"),
                ("am_mul Q e o V a u → False) ∧", "am_mul Q e o V a u → SameRow Q V a) ∧"),
                ("am_mul Q e o I a u → False) ∧", "am_mul Q e o I a u → SameRow Q I a) ∧"),
                ("(¬ CountDvd Q e o p m) → am_mul Q e o E a u → False) ∧", "am_mul Q e o E a u → False) ∧"),
                ("am_mul Q e o F F J →\n      DivisorRead Q e o n c s →", "am_mul Q e o F F J →"),
                ("am_mul Q e o a b h → am_mul Q e o J h y → Within Q e o y s",
                 "am_mul Q e o a b h → am_mul Q e o J h y → Within Q e o y n"),
                ("am_mul Q e o a a h → am_mul Q e o J h y → Smaller Q e o y s",
                 "am_mul Q e o a a h → am_mul Q e o J h y → Within Q e o y s"),
                ("OPContactMinimum Q e o d b S m ∧ OPRowProduct Q e o B h m",
                 "OPContactMinimum Q e o d b S m ∧ OPRowProduct Q e o B h v"),
                ("OPContactMinimum Q e o d b S y → SameRow Q m y",
                 "OPContactMinimum Q e o d b S y → SameRow Q m e"),
                ("OPDistanceContact Q e o d b T R y ↔ OPDivisorContact",
                 "OPDistanceContact Q e o d b T R y → OPDivisorContact"),
                ("OPRowProduct Q e o B h y → (∀ c, B c → Within Q e o m c) → Smaller Q e o e h →",
                 "OPRowProduct Q e o B h y → (∀ c, B c → Within Q e o m c) →"),
                ("Within Q e o y u →\n          ¬ OPDistanceContact Q e o d b T R y",
                 "Within Q e o y x →\n          ¬ OPDistanceContact Q e o d b T R y"),
                ("OPContactMinimum Q e o d b R n ∧ OPDistanceContact Q e o d b T R n",
                 "OPContactMinimum Q e o d b R n ∧ OPDistanceContact Q e o d b T R u"),
                ("B c → OPContactFactor Q e o d b R c ∧", "B c → CountPrime Q e o c ∧"),
                ("Within Q e o n u ∧ (Smaller Q e o e H → Smaller Q e o x n)",
                 "Within Q e o n u ∧ Smaller Q e o x n"),
                ("OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y))",
                 "OPNestRead Q e o d b p q ∧ CountCoprime Q e o p y))"),
                ("am_mul Q e o E a u → False) ∧", "am_mul Q e o E a u → SameRow Q E a) ∧"),
                ("am_mul Q e o a v u → Within Q e o J v", "am_mul Q e o a v u → Within Q e o T v"),
                ("am_mul Q e o J h y →\n      Within Q e o y s", "am_mul Q e o J h y → Within Q e o y n"),
                ("am_mul Q e o J h y → Smaller Q e o y s", "am_mul Q e o J h y → Within Q e o y s"),
                ("Within Q e o q x → CountDvd Q e o q B →", "CountDvd Q e o q B →"),
                ("OPRowProduct Q e o S t v → Smaller Q e o e t →", "OPRowProduct Q e o S t v →"),
                ("OPSpacingPair Q e o d b S h r s →\n      CountGCD Q e o r s q",
                 "OPSpacingPair Q e o d b S h r s → CountDvd Q e o q r"),
                ("am_mul Q e o j l r → CountDvd Q e o q r", "am_mul Q e o j l r → CountDvd Q e o q l"),
                ("∃ h k r s, OPSpacingTriangle Q e o d b S h k r s", "∃ h r s, OPSpacingTriangle Q e o d b S h h r s"),
                ("OPSpacingTriangle Q e o d b S h k r s →\n      CountGCD Q e o r s q",
                 "OPSpacingTriangle Q e o d b S h k r s → CountGCD Q e o r s e"),
                ("OPSpacingFamily Q e o d b S q ∧", "OPSpacingFamily Q e o d b S p ∧"),
                ("∀ h k r s, OPSpacingTriangle Q e o d b S h k r s → CountDvd Q e o c r",
                 "∀ h k r s, OPSpacingTriangle Q e o d b S h k r s → CountDvd Q e o c s"),
                ("CountDvd Q e o q U ∧ (¬ SameRow Q q t) ∧ CongruentCount Q e o t q e",
                 "CountDvd Q e o q U ∧ (¬ SameRow Q q t)"),
                ("(¬ CountDvd Q e o t F) → am_mul Q e o t F U →", "am_mul Q e o t F U →"),
                ("∃ r, CountPrime Q e o r ∧ CountDvd Q e o r F ∧ CongruentCount Q e o t r e",
                 "∃ r, CountPrime Q e o r ∧ CountDvd Q e o r U ∧ CongruentCount Q e o t r e"),
                ("am_mul Q e o U a u → False) ∧", "am_mul Q e o U a u → SameRow Q U e) ∧"),
                ("am_mul Q e o a v u → Within Q e o E v", "am_mul Q e o a v u → Within Q e o N v"),
                ("am_mul Q e o N h y → Within Q e o y n", "am_mul Q e o N h y → Within Q e o y s"),
                ("am_mul Q e o N h y → Smaller Q e o y n", "am_mul Q e o N h y → Within Q e o y n"),
                ("am_mul Q e o R a u → False) ∧", "am_mul Q e o S a u → False) ∧"),
                ("am_mul Q e o a v u → Smaller Q e o R v", "am_mul Q e o a v u → Within Q e o R v"),
                ("am_mul Q e o a b h → am_mul Q e o T h y", "am_mul Q e o a a h → am_mul Q e o T h y"),
                ("am_mul Q e o T h y → Smaller Q e o y s", "am_mul Q e o T h y → Within Q e o y s"),
                ("OPNestHit Q e o F k v p q ∧ CountDvd Q e o c q", "OPNestHit Q e o F k v p q"),
                ("am_mul Q e o j a z → Within Q e o z r → OPSiftBudget", "am_mul Q e o j a z → OPSiftBudget"),
                ("∀ E, OPSiftBudget Q e o d k E a →", "∀ E, OPSiftBudget Q e o d k E k →"),
                ("Smaller Q e o m c ∧ ¬ E c", "Within Q e o m c ∧ ¬ E c"),
                ("CountDvd Q e o c q ∧ (¬ E c) ∧ ¬ B c", "CountDvd Q e o c q ∧ ¬ B c"),
                ("Within Q e o c L ∧ (¬ E c) ∧ ¬ B c", "Within Q e o c L ∧ (¬ E c)"),
                ("OPSiftBudget Q e o d k E a) ∧", "OPSiftBudget Q e o d k E k) ∧"),
                ("am_mul Q e o S a u → False) ∧", "am_mul Q e o S a u → CountPrime Q e o S) ∧"),
                ("am_mul Q e o a v u → Within Q e o R v", "am_mul Q e o a v u → Within Q e o S v"),
                ("am_mul Q e o S h y → Smaller Q e o y n", "am_mul Q e o S h y → Within Q e o y n"),
                ("∃ r, am_mul Q e o W T r ∧", "∃ r, am_mul Q e o W H r ∧"),
                ("OPChorusEntry Q e o d b T A C j L z V v p q) ∧",
                 "OPChorusEntry Q e o d b H A C j L z V v p q) ∧"),
                ("∀ t, OPChorusHit Q e o d j L z p t → SameRow Q t q",
                 "∀ t, OPChorusHit Q e o d j L z p t → SameRow Q t e"),
                ("OPChorusHit Q e o d j L z r s →", "OPChorusHit Q e o d j L z p s →"),
                ("OPPartnerMark Q e o L x A ↔ CountDvd Q e o t s",
                 "OPPartnerMark Q e o L x A ↔ CountDvd Q e o s t"),
                ("CountPrime Q e o n ↔ CountDvd Q e o t s", "CountPrime Q e o n ↔ CountDvd Q e o s t"),
                ("CongruentCount Q e o S u e → CountDvd Q e o h L",
                 "CongruentCount Q e o S u e → CountDvd Q e o L h"),
                ("am_mul Q e o a v u → ¬ CountPrime Q e o v",
                 "am_mul Q e o a v u → CountPrime Q e o v"),
                ("(¬ CountPrime Q e o v) ∧ CountPrime Q e o q", "CountPrime Q e o q"),
                ("(¬ SameRow Q r e) ∧ am_mul Q e o q r v", "am_mul Q e o q r v"),
                ("OPBatch Q e o g o J U → CountDvd Q e o q U",
                 "OPBatch Q e o g o J U → CountDvd Q e o q F"),
                ("(¬ SameRow Q W o) ∧ ∀ b, rc_count Q e o b →", "∀ b, rc_count Q e o b →"),
                ("OPSpaceAt Q e o d b A C p q", "OPSpaceAt Q e o d b A C p e"),
                ("Smaller Q e o j H → OPNestAvoid Q e o d b R j",
                 "Within Q e o j H → OPNestAvoid Q e o d b R j"),
                ("Smaller Q e o N v) ∧", "Within Q e o N v) ∧"),
                ("am_mul Q e o F h y → Smaller Q e o y n", "am_mul Q e o l h y → Smaller Q e o y n"),
                ("am_mul Q e o S L W → am_mul Q e o W W N", "am_mul Q e o S k W → am_mul Q e o W W N"),
                ("OPNestHit Q e o F k v p' q", "OPNestHit Q e o F k v p q"),
                ("Smaller Q e o g H → OPNestAvoid Q e o d b S j",
                 "Smaller Q e o g H → OPNestAvoid Q e o d b S g"),
                ("Smaller Q e o k H → OPNestAvoid Q e o d b S k",
                 "Within Q e o k H → OPNestAvoid Q e o d b S k"),
                ("OPNestAvoid Q e o d b S h ↔ ∃ p, S p", "OPNestAvoid Q e o d b S e ↔ ∃ p, S p"),
                ("OPNestAvoid Q e o d b S H))", "OPNestAvoid Q e o d b S e))"),
                ("OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A",
                 "OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x B"),
                ("Smaller Q e o L r ∧ CongruentCount Q e o t p e",
                 "Within Q e o L r ∧ CongruentCount Q e o t p e"),
                ("am_mul Q e o r x m ∧ (¬ CountDvd Q e o S x)",
                 "am_mul Q e o r x m ∧ (¬ CountDvd Q e o S m)"),
                ("am_mul Q e o a v u → Within Q e o U v", "am_mul Q e o a v u → Within Q e o T v"),
                ("am_mul Q e o U h y → Smaller Q e o y s", "am_mul Q e o U h y → Within Q e o y s"),
                ("am_mul Q e o a v u → Within Q e o T v", "am_mul Q e o a v u → Within Q e o S v"),
                ("am_mul Q e o T h y → Smaller Q e o y s", "am_mul Q e o T h y → Within Q e o y s"),
                ("Within Q e o E W →", "Within Q e o W E →"),
                ("OPManyBlock Q e o F k v m p' a", "OPManyBlock Q e o F k v m p a"),
                ("OPNearHit Q e o F y z q g →", "OPNearHit Q e o F y z q c →"),
                ("CountDvd Q e o Y W ↔ SameRow Q t q", "CountDvd Q e o Y W ↔ SameRow Q t e"),
                ("OPPartnerMark Q e o L x A ↔ CountDvd Q e o Y V",
                 "OPPartnerMark Q e o L x A ↔ CountDvd Q e o Y U"),
                ("am_mul Q e o l b j → Smaller Q e o j n", "am_mul Q e o l b j → Within Q e o j n"),
                ("(¬ SameRow Q r t) → am_mul Q e o t t N → False",
                 "(¬ SameRow Q r t) → am_mul Q e o d t N → False"),
                ("CountDvd Q e o h V ↔ CountPrime Q e o n", "CountDvd Q e o p V ↔ CountPrime Q e o n"),
                ("CongruentCount Q e o h b i ↔ CongruentCount Q e o p t q",
                 "CongruentCount Q e o h b i ↔ CongruentCount Q e o p t e"),
                ("CountDvd Q e o p U ∧ CountDvd Q e o h V))", "CountDvd Q e o p U ∧ CountDvd Q e o p V))"),
                ("OPPartnerMark Q e o L x A ↔ CountDvd Q e o h V",
                 "OPPartnerMark Q e o L x A ↔ CountDvd Q e o h U"),
                ("am_mul Q e o i b j → Smaller Q e o j s", "am_mul Q e o i b j → Within Q e o j s"),
                ("am_mul Q e o T a u → (¬ CountDvd", "am_mul Q e o S a u → (¬ CountDvd"),
                ("CountDvd Q e o r q → ¬ CountDvd Q e o r W", "CountDvd Q e o r q → ¬ CountDvd Q e o r u"),
                ("(¬ CountDvd Q e o u W) ↔ ∃ j b c v", "(¬ CountDvd Q e o u W) → ∃ j b c v"),
                ("Within Q e o s g ∧ ¬ CountDvd Q e o u W", "Within Q e o s g ∧ CountDvd Q e o u W"),
                ("CountGCD Q e o W n q ∧ pmv_pair", "CountGCD Q e o W n p ∧ pmv_pair"),
                ("CountDvd Q e o g W ↔ CountDvd Q e o g x", "CountDvd Q e o g V ↔ CountDvd Q e o g x"),
                ("(¬ CountDvd Q e o p V) ↔ SameRow Q l e", "(¬ CountDvd Q e o p V) ↔ SameRow Q b e"),
                ("OPPartnerMark Q e o L x A ↔ ¬ CountDvd Q e o p V",
                 "OPPartnerMark Q e o L x A ↔ ¬ CountDvd Q e o p W"),
                ("am_mul Q e o t b j → Smaller Q e o j n", "am_mul Q e o d b j → Smaller Q e o j n"),
                ("OPGridDist Q e o m r s v → SameRow Q u v", "OPGridDist Q e o m i j v → SameRow Q u v"),
                ("TurnRoot Q e o p ∧ Within Q e o h p", "TurnRoot Q e o p ∨ Within Q e o h p"),
                ("∀ k i s, rc_count Q e o k → Within Q e o z k", "∃ k i s, rc_count Q e o k ∧ Within Q e o z k"),
                ("am_mul Q e o r u v ∧ Smaller Q e o v p", "am_mul Q e o r u v ∧ Smaller Q e o u p"),
                ("Within Q e o c v →\n          ¬ RowMoved", "Within Q e o c u →\n          ¬ RowMoved"),
                ("OPPartnerMark Q e o L x A ↔ SameRow Q q e", "OPPartnerMark Q e o L x B ↔ SameRow Q q e"),
                ("Smaller Q e o u p ∧\n        am_mul Q e o b q v", "Smaller Q e o x p ∧\n        am_mul Q e o b q v"),
                ("CountGCD Q e o s n q ∧ CountCoprime Q e o t n",
                 "CountGCD Q e o s n p ∧ CountCoprime Q e o t n"),
                ("OPColumnReturn Q e i y v' ∧ CountGCD Q e o v' n q",
                 "OPColumnReturn Q e i x v' ∧ CountGCD Q e o v' n q"),
                ("CountLength Q e o q m ∧ IntrinsicSum Q m e l", "CountLength Q e o n m ∧ IntrinsicSum Q m e l"),
                ("OPPartnerMark Q e o L x A ↔ SameRow Q l e", "OPPartnerMark Q e o L x B ↔ SameRow Q l e"),
                ("am_mul Q e o f a u → (¬ CountDvd Q e o d m) → (¬ SameRow Q r f) → False",
                 "am_mul Q e o f a u → (¬ CountDvd Q e o d m) → False"),
                ("OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A ∧",
                 "OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x B ∧"),
                ("OPDualLaws Q e o K L ∧", "OPDualLaws Q e o L K ∧"),
                ("¬ RowMoved Q (rc_count Q e o) A z) ↔", "¬ RowMoved Q (rc_count Q e o) B z) ↔"),
                ("OPPartnerMark Q e o L x A ↔ OPColumnReturn", "OPPartnerMark Q e o L x B ↔ OPColumnReturn"),
                ("t h u v k →\n          SameRow Q y v)) ∧", "t h u v k →\n          SameRow Q j k)) ∧"),
                ("CongruentCount Q e o f r e ∧ ¬ SameRow Q r t", "CongruentCount Q e o f r e"),
                ("am_mul Q e o d b j → Smaller Q e o j n", "am_mul Q e o d b j → Smaller Q e o b n"),
                ("OPSilent Q e o a ∧ CountDvd Q e o a f'", "OPSilent Q e o a ∧ CountDvd Q e o a m"),
                ("CountDvd Q e o h n ∧ ¬ CountDvd Q e o h y", "CountDvd Q e o h n ∧ ¬ CountDvd Q e o p y"),
                ("rpow_at Q e o k h l ∧", "rpow_at Q e o k b l ∧"),
                ("Within Q e o a h →\n          (∀ r, S r", "Within Q e o a x →\n          (∀ r, S r"),
                ("(∀ t, S t → ¬ CountDvd Q e o p t)", "(∀ t, S t → ¬ SameRow Q p t)"),
                ("Smaller Q e o h y ∧ Within Q e o y x", "Smaller Q e o b y ∧ Within Q e o y x"),
                ("am_mul Q e o f b j → am_mul Q e o t n z", "am_mul Q e o d b j → am_mul Q e o t n z"),
                ("am_mul Q e o f p x → am_mul Q e o d x z", "am_mul Q e o f p x → am_mul Q e o d p z"),
                ("SameRow Q v a ∨ ∃ b, am_mul Q e o t a b ∧ SameRow Q v b", "SameRow Q v a"),
                ("am_mul Q e o t a u → (¬ CountDvd Q e o d m) →", "am_mul Q e o t a u →"),
                ("OPColumnReturn Q e i t s →\n                ¬ RowMoved", "OPColumnReturn Q e j t s →\n                ¬ RowMoved"),
                ("OPPrimePart Q e o p u t", "CountDvd Q e o p t"),
                ("Smaller Q e o b q ∨ SameRow Q n p", "SameRow Q n p"),
                ("Within Q e o i b → CountDvd Q e o i y", "Within Q e o i b → CountDvd Q e o i p"),
                ("Smaller Q e o r n ∨ OPCenterAgreement Q e o y", "OPCenterAgreement Q e o y"),
                ("OPSharedImage Q e o j y p p ∧ OPSharedImage Q e o j y n n",
                 "OPSharedImage Q e o j y p p ∧ OPSharedImage Q e o j y p p"),
                ("rpow_at Q e o t a h → (¬ CongruentCount Q e o z r e) → Within Q e o z h",
                 "rpow_at Q e o l a h → (¬ CongruentCount Q e o z r e) → Within Q e o z h"),
                ("CongruentCount Q e o z c d → CountDvd Q e o d q",
                 "CongruentCount Q e o z c d → Within Q e o q t"),
                ("SameRow Q u a → IntrinsicSum Q p e n → IntrinsicSum Q x x n → False",
                 "SameRow Q u a → IntrinsicSum Q p e n → IntrinsicSum Q x x n → (¬ CountDvd Q e o d x) → False"),
                ("am_mul Q e o a p b →\n      Smaller Q e o b n", "am_mul Q e o a p b → Smaller Q e o b s"),
                ("am_mul Q e o d p z → Smaller Q e o z v", "am_mul Q e o d p z → Within Q e o z v"),
                ("OPSharedImage Q e o i x p g ↔ CountDvd Q e o g n ∧ CountDvd Q e o g p",
                 "OPSharedImage Q e o i x p g ↔ CountDvd Q e o g n"),
                ("OPSharedImage Q e o i x p p → SameRow Q n p", "OPSharedImage Q e o i x n p → SameRow Q n p"),
                ("CountDvd Q e o j q ∧ am_mul Q e o p j r", "am_mul Q e o p j r"),
                ("OPSharedImage Q e o i x p n ↔ OPColumnReturn Q e i x p",
                 "OPSharedImage Q e o i x p p ↔ OPColumnReturn Q e i x p"),
                ("OPSharedImage Q e o j x p p ∧ OPSharedImage Q e o j x n n",
                 "OPSharedImage Q e o j x p p ∧ OPSharedImage Q e o j x p n"),
                ("CountEven Q e o x ∧ OPCenterAgreement Q e o x", "CountEven Q e o x"),
                ("OPColumnReturn Q e i x p ↔ OPTwoFaces Q e o i z t",
                 "OPColumnReturn Q e i x p → OPTwoFaces Q e o i z t"),
                ("∀ j, Turn Q e o j → OPFirstRow Q e o j x p ∧ OPColumnReturn Q e j x p",
                 "∀ j, Turn Q e o j → OPFirstRow Q e o j x p"),
                ("OPOffAgreement Q e o p m x v", "OPOffAgreement Q e o p m x x"),
                ("OPOffAgreement Q e o p m x y → Within Q e o b l", "OPOffAgreement Q e o p m x y → Within Q e o g l"),
                ("OPOffAgreement Q e o p m x y ∧ CountCoprime Q e o p n",
                 "OPOffAgreement Q e o p m x y ∧ CountCoprime Q e o p e"),
                ("Smaller Q e o n k ∧ am_mul Q e o n k c", "Within Q e o n k ∧ am_mul Q e o n k c"),
                ("Smaller Q e o m u ∧ Smaller Q e o m v", "Smaller Q e o m u"),
                ("CountCover Q e o q ∧ CountDvd Q e o q s", "CountDvd Q e o q s"),
                ("am_mul Q e o j h u ∧ am_mul Q e o k g u", "am_mul Q e o j h u"),
                ("Smaller Q e o m p ∧ Smaller Q e o m q ∧", "Smaller Q e o m p ∧"),
                ("NormAt Q e o u v ∧ Divides Q e o i u z", "NormAt Q e o u v"),
                ("SameRow Q x y ↔ SameRow Q n m", "SameRow Q x y ↔ n = m"),
                ("z r q p b l m n t", "z r q p b l m n z"),
                ("IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C", "IntrinsicSum Q A B s"),
                ("o h g g b y k →", "o g h g b y k →"),
                ("o h g g u Y₂ K₂", "o h g g k Y₂ K₂"),
                ("DivisorRead Q e o v c s ∧\n          TripleTrace", "TripleTrace"),
                ("¬ Via Q e o (Gaussian Q e o i)", "Via Q e o (Gaussian Q e o i)"),
                ("∀ g u y j, Divides Q e o i u z →", "∀ g u y j, Divides Q e o i u u →"),
                ("Contact.Row (OPNames Q o) c b ∧ ¬ c = b", "Contact.Row (OPNames Q o) c b"),
                ("Contact.Row Q c b ∧ ¬ c = b", "Contact.Row Q c b"),
                ("hs_member K L (OPLaws Q e o)", "OPLaws Q e o")):
            with self.subTest(original=original):
                self.assertIn(original, source)
                with self.assertRaisesRegex(ValueError, "Changed public claim"):
                    audit.public_claims(source.replace(original, changed, 1))

    def test_pinned_counts(self):
        self.assertEqual(len(audit.declarations(audit.files())), 2167)
        with patch.object(audit, "LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed count ledger"):
                audit.files()

    def test_path_suppliers(self):
        self.assertEqual([p.stem for p in audit.row_sources()], ["RHResidualEdge", "RHResidualCover"])
        self.assertEqual(audit.imports(audit.files("OPRowPacket")[-1]),
                         ["OPNameRepeat", "RHResidualCover", "RHDiamond", "RHTripleReading"])
        for name in audit.PATH_READINGS:
            with self.subTest(name=name), patch.dict(audit.PATH_READINGS, {name: "changed"}):
                with self.assertRaisesRegex(ValueError, "Changed " + name):
                    list(audit.row_sources())

    def test_imports(self):
        self.assertEqual(audit.imports(audit.files("OPParity")[-1]), ["CountReturn"])
        for name in ("Mathlib", "Std", "Lean", "Init", "CountModel", "HBReturn"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(f"import {name}\nset_option autoImplicit false\n", {"CountReturn"})

    def test_changed_supplier(self):
        name = audit.NS + "divisor_prime"
        with self.assertRaisesRegex(ValueError, "Changed predecessor"):
            audit.suppliers({name: [name, "theorem", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "Changed recording"):
            audit.suppliers({}, {name: [name, [], []]})


class GuardControls(unittest.TestCase):
    def exercise(self, name="OPParity", peak=800, write=True, persistent=False):
        with TemporaryDirectory() as folder, patch.object(audit, "peak_mib", return_value=peak):
            source = Path(folder) / (name + ".lean")
            source.write_text("test")
            obj = source.with_suffix(".olean")
            attempts = []

            def supervise(cmd, fd):
                self.assertEqual(source.read_text(), "test")
                self.assertFalse(obj.exists())
                attempts.append((cmd, fd))
                if write:
                    obj.write_text("object")
                if persistent or len(attempts) == 1:
                    raise RuntimeError("Resident memory is unavailable or above the guard threshold.")
                return 0

            guard = SimpleNamespace(Stopped=RuntimeError, RSS_MB=9536, supervise=supervise)
            with patch("builtins.print"):
                if peak <= 0 or peak >= guard.RSS_MB or name == "CheckOP" or not write or persistent:
                    with self.assertRaises(RuntimeError):
                        audit.compile_source(SimpleNamespace(guard=guard), 7, source, "lean")
                else:
                    self.assertEqual(audit.compile_source(SimpleNamespace(guard=guard), 7, source, "lean"), 0)
            return attempts

    def test_discard_before_fresh_attempt(self):
        self.assertEqual(self.exercise(), [("lean", 7)] * 2)
        self.assertEqual(len(self.exercise(persistent=True)), 4)

    def test_never_retry_audit_or_unconfirmed_peak(self):
        for options in ({"name": "CheckOP"}, {"peak": 0}, {"peak": 9536}, {"write": False}):
            with self.subTest(options=options):
                self.assertEqual(len(self.exercise(**options)), 1)


class ComparisonInventory(unittest.TestCase):
    """Mutate only in-memory copies of the package's saved kernel output."""

    @classmethod
    def setUpClass(cls):
        cls.raw = read_kernel(audit.SAVED)
        cls.summary = audit.inventory(cls.raw)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.rows, self.records, self.groups, _, _ = self.kernel
        self.data = {r[0]: r for r in self.rows}
        self.args = {r[0]: r[1] for r in self.records}

    def rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            audit.inventory(json.dumps(self.kernel).encode())

    def test_saved_sources_and_inventory(self):
        self.assertEqual(self.summary, json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.summary["other_helpers"], [])
        self.assertEqual(self.args[audit.ENTRY], self.args[audit.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertGreater(self.summary["model_nat_declarations"], 0)
        self.assertIn(audit.ENTRY, audit.lock.closure(self.data, audit.MODEL))

    def test_name_counterexample_is_independent(self):
        anchor = audit.lock.closure(self.data, audit.lock.ANCHOR)
        names = audit.lock.closure(self.data, audit.NS + "op_name_repeat")
        arithmetic = audit.lock.closure(self.data, audit.NS + "op_laws")
        local = {n for n in audit.declarations(audit.files())
                 if n.startswith(audit.NS + "op_name_") or n == audit.NS + "OPNames"}
        matches = {audit.NS + "op_name_" + suffix for suffix in
                   ("axis.match_1", "axis.match_2", "views_down.match_1",
                    "views_down.match_2", "repeat.match_1")}
        self.assertEqual(names, anchor | local | matches)
        self.assertTrue(arithmetic.isdisjoint(local | matches))
        for n in matches:
            self.assertEqual(self.data[n][1], "definition")
            self.assertTrue(set(self.data[n][3]) <= anchor | local)
        self.assertIn("¬c = b", self.data[audit.MODEL][2])
        self.assertIn("∀ (u : X), Contact.A Q u b", self.data[audit.MODEL][2])

    def test_paths_are_the_original_observations(self):
        for label, observations in (
                ("op_row_diamond", ("Via", "PairTrace", "PacketStep", "CellStep", "CellRatio")),
                ("op_row_cube", ("CubeReading", "CubePath", "TripleTrace", "NormStep", "CellRatio")),
                ("op_scans_far", ("Via", "CubePath", "DivisorRead", "PairTrace", "TripleTrace")),
                ("op_via_far", ("Via", "Divides", "PacketStep", "CoverStep"))):
            scope = audit.lock.closure(self.data, audit.NS + label)
            self.assertTrue({audit.NS + name for name in observations} <= scope)
            self.assertFalse(any(name.endswith(".DistinctAxis") for name in scope))
            self.assertNotIn(audit.NS + "OPNames", scope)
            self.assertNotIn(audit.FIELD, scope)

    def test_nonrecursive_images(self):
        for result in ("op_relative", "op_image_far", "op_image_prescribe"):
            scope = audit.lock.closure(self.data, audit.NS + result)
            self.assertIn(audit.NS + "CountCover", scope)
            for helper in ("CountPrime", "PrimeEquation", "count_prime_factor", "op_sieve",
                           "op_avoid", "op_far", "op_unbounded"):
                self.assertNotIn(audit.NS + helper, scope)
        fresh = audit.lock.closure(self.data, audit.NS + "op_image_far")
        for helper in ("OPImmediate", "ImmediateRowImage", "count_action_cover"):
            self.assertIn(audit.NS + helper, fresh)

    def test_additive_obstructions(self):
        for name in ("OPGapGenerated", "OPGapHit", "OPGapStep"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            for helper in ("CountDvd", "CountPrime", "CountCover", "OPGapState"):
                self.assertNotIn(audit.NS + helper, scope)
            self.assertNotIn(audit.JOINT + "am_mul", scope)
        generated = audit.lock.closure(self.data, audit.NS + "OPGapGenerated")
        self.assertIn(audit.NS + "OPGapStep", generated)
        for name in ("op_column_unique", "op_gap_column", "op_gap_escape"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            self.assertIn(audit.NS + "CountCover", scope)
            for helper in ("CountPrime", "PrimeEquation", "count_prime_factor", "op_line", "op_sieve"):
                self.assertNotIn(audit.NS + helper, scope)

    def test_cycle_premises(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPDivisorCycle")
        self.assertIn(audit.JOINT + "rpow_at", scope)
        for helper in ("DivisorRead", "CountPrime"):
            self.assertIn(audit.NS + helper, scope)
        for helper in ("CountCoprime", "Within", "Smaller", "op_cycle_back", "op_cycle_cases"):
            self.assertNotIn(audit.NS + helper, scope)
        for name in ("op_cycle_cases", "op_cycle_back", "op_prime_sevenths"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            self.assertNotIn(audit.NS + "op_prime_cubic", scope)

    def test_faces_without_prime_predicate(self):
        only = audit.lock.closure(self.data, audit.NS + "OPTwoFaces")
        for name in ("Gaussian", "NormAt", "Associate"):
            self.assertIn(audit.NS + name, only)
        for name in ("CountPrime", "CountCover", "OPFaceRead", "PrimeEquation", "OPGapHit"):
            self.assertNotIn(audit.NS + name, only)
        for result in ("op_face_product", "op_face_class", "op_face_realize", "op_face_only",
                       "op_face_copies", "op_face_transfer", "op_face_far"):
            scope = audit.lock.closure(self.data, audit.NS + result)
            for name in ("CountPrime", "PrimeEquation", "count_prime_factor", "op_sieve", "op_line"):
                self.assertNotIn(audit.NS + name, scope)
            self.assertIn(audit.NS + "OPFaceRead", scope)

    def test_exact_contributions(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPTwoDonors")
        for name in ("OPExactAt", "CountMultiplicity", "CountPrime", "DivisorRead"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_cycle_two", "OPFreePeriod", "OPDivisorCycle", "op_cube_two"):
            self.assertNotIn(audit.NS + name, scope)
        scope = audit.lock.closure(self.data, audit.NS + "op_cycle_two")
        for name in ("op_free_lift", "op_return_once", "op_donor_length_free", "op_weight_bound",
                     "op_square_linear", "op_square_cancel", "op_split_read"):
            self.assertIn(audit.NS + name, scope)

    def test_full_scan_and_consequences(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPWeightScan")
        for name in ("OPFullBlock", "CountPrime", "DivisorRead"):
            self.assertIn(audit.NS + name, scope)
        for name in ("OPCorrection", "CongruentCount", "op_cycle_weight", "OPTwoDonors"):
            self.assertNotIn(audit.NS + name, scope)
        scope = audit.lock.closure(self.data, audit.NS + "op_prime_narrow")
        for name in ("op_square_excluded", "op_scale_witness", "op_cycle_floor"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_prime_sevenths", "op_cycle_weight"):
            self.assertNotIn(audit.NS + name, scope)

    def test_transfers_without_prime_predicate(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPOffAgreement")
        for name in ("CountDvd", "CongruentCount"):
            self.assertIn(audit.NS + name, scope)
        for name in ("CountPrime", "CountCover", "Gaussian", "PrimeEquation", "OPGapClear"):
            self.assertNotIn(audit.NS + name, scope)
        for result in ("op_off_exact", "op_off_read", "op_off_transfer", "op_off_quadratic"):
            scope = audit.lock.closure(self.data, audit.NS + result)
            for name in ("CountPrime", "PrimeEquation", "op_line", "op_sieve"):
                self.assertNotIn(audit.NS + name, scope)

    def test_band_value_before_identification(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPBandValue")
        for name in ("OPRowProduct", "OPResidueBand"):
            self.assertIn(audit.NS + name, scope)
        for name in ("rpow_at", "am_mul"):
            self.assertIn(audit.JOINT + name, scope)
        for name in ("CountPrime", "CountCover", "CongruentCount", "op_band_test"):
            self.assertNotIn(audit.NS + name, scope)
        build = audit.lock.closure(self.data, audit.NS + "op_band_value")
        back = audit.lock.closure(self.data, audit.NS + "op_band_back")
        for scope in (build, back):
            for name in ("CountPrime", "PrimeEquation", "op_prime_return", "op_sieve"):
                self.assertNotIn(audit.NS + name, scope)
        forward = audit.lock.closure(self.data, audit.NS + "op_band_forward")
        for name in ("op_prime_return", "op_multiple_return", "op_pair_dvd"):
            self.assertIn(audit.NS + name, forward)

    def test_repeated_lengths_precede_cycle(self):
        pair = audit.lock.closure(self.data, audit.NS + "op_length_pair")
        for name in ("op_pure_length", "op_pure_order", "op_length_rest", "op_length_complement"):
            self.assertIn(audit.NS + name, pair)
        for name in ("op_cycle_index", "op_cycle_once", "OPExactAt", "op_cube_two"):
            self.assertNotIn(audit.NS + name, pair)
        cycle = audit.lock.closure(self.data, audit.NS + "op_cube_index")
        for name in ("op_cycle_index", "op_idempotent_sum", "op_length_repeat", "op_cycle_base"):
            self.assertIn(audit.NS + name, cycle)

    def test_projector_before_its_readings(self):
        form = audit.lock.closure(self.data, audit.NS + "OPBandProjector")
        for name in ("OPRowProduct", "OPResidueBand", "rpow_at", "am_mul", "CountDvd"):
            self.assertIn(audit.supplier_name(name), form)
        build = audit.lock.closure(self.data, audit.NS + "op_projector_exists")
        for scope in (form, build):
            for name in ("CountPrime", "CountCover", "op_prime_return", "op_projector_nonzero"):
                self.assertNotIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "CongruentCount", form)
        window = audit.lock.closure(self.data, audit.NS + "op_projector_window")
        full = audit.lock.closure(self.data, audit.NS + "op_projector_unbounded")
        self.assertIn(audit.NS + "op_partial", window)
        self.assertNotIn(audit.NS + "op_projector_end", window)
        self.assertIn(audit.NS + "op_projector_end", full)
        self.assertNotIn(audit.NS + "op_partial", full)

    def test_orbit_bounds_before_divisor_cycle(self):
        bound = audit.lock.closure(self.data, audit.NS + "op_orbit_bound")
        for name in ("op_peak_constant", "op_quarter_lift", "op_word_match", "op_orbit_cancel"):
            self.assertIn(audit.NS + name, bound)
        for name in ("DivisorRead", "OPExactAt", "op_root_exhaust", "op_cycle_two"):
            self.assertNotIn(audit.NS + name, bound)
        strict = audit.lock.closure(self.data, audit.NS + "op_prime_strict")
        for name in ("op_root_exhaust", "op_length_repeat", "op_orbit_bound", "op_cycle_two",
                     "op_repeated_size", "op_cycle_cases", "op_no_cycle"):
            self.assertIn(audit.NS + name, strict)
        for name in ("op_cycle_weight", "op_prime_narrow", "op_cube_weight"):
            self.assertNotIn(audit.NS + name, strict)

    def test_norm_product_before_prime_tests(self):
        build = audit.lock.closure(self.data, audit.NS + "op_batch_exists")
        for name in ("CountPrime", "CountGCD", "OPBandProjector", "CountCover"):
            self.assertNotIn(audit.NS + name, build)
        split = audit.lock.closure(self.data, audit.NS + "op_batch_extract")
        self.assertIn(audit.NS + "op_batch_hit", split)
        self.assertNotIn(audit.NS + "op_batch_once", split)
        self.assertNotIn(audit.NS + "op_projector_unit", split)
        once = audit.lock.closure(self.data, audit.NS + "op_batch_once")
        self.assertIn(audit.NS + "op_ordered_roots", once)
        self.assertNotIn(audit.NS + "OPBandProjector", once)
        unit = audit.lock.closure(self.data, audit.NS + "op_batch_unit")
        self.assertIn(audit.NS + "op_batch_include", unit)
        self.assertNotIn(audit.NS + "op_batch_hit", unit)

    def test_double_band_construction_and_both_directions(self):
        for root in ("OPDoubleBand", "op_double_band_exists", "op_projector_live"):
            build = audit.lock.closure(self.data, audit.NS + root)
            for name in ("CountPrime", "CountCover", "op_band_all", "op_batch_hit"):
                self.assertNotIn(audit.NS + name, build)
        recover = audit.lock.closure(self.data, audit.NS + "op_double_band_hit")
        keep = audit.lock.closure(self.data, audit.NS + "op_double_band_keep")
        self.assertIn(audit.NS + "op_projector_fifth", recover)
        self.assertNotIn(audit.NS + "op_projector_fifth", keep)
        for path in (recover, keep):
            self.assertIn(audit.NS + "op_double_band_order", path)
        unbounded = audit.lock.closure(self.data, audit.NS + "op_double_band_unbounded")
        for name in ("op_double_band_exists", "op_double_band_keep", "op_double_band_hit"):
            self.assertIn(audit.NS + name, unbounded)

    def test_return_and_first_encounter_are_independent(self):
        for name in ("OPColumnReturn", "OPFirstRow"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            for term in ("CountPrime", "CountDvd", "CountCover", "PrimeEquation", "NormAt",
                         "OPBandProjector", "OPBatch"):
                self.assertNotIn(audit.NS + term, scope)
        for root in ("op_column_exists", "op_first_row_whole"):
            scope = audit.lock.closure(self.data, audit.NS + root)
            self.assertNotIn(audit.NS + "CountPrime", scope)
        supply = audit.lock.closure(self.data, audit.NS + "op_first_row_far")
        self.assertIn(audit.NS + "op_far", supply)
        self.assertNotIn(audit.NS + "op_first_row_whole", supply)
        split = audit.lock.closure(self.data, audit.NS + "op_first_row_split")
        self.assertIn(audit.NS + "op_five_gap", split)
        identify = audit.lock.closure(self.data, audit.NS + "op_first_row_return")
        self.assertNotIn(audit.NS + "op_first_row_far", identify)
        self.assertNotIn(audit.NS + "op_first_row_split", identify)

    def test_center_existence_and_agreement(self):
        for name in ("OPSharedImage", "OPCenterAgreement"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            self.assertIn(audit.NS + "OPColumnReturn", scope)
            for term in ("CountPrime", "CountDvd", "CountCover", "PrimeEquation", "OPFirstRow",
                         "NormAt", "OPBatch", "OPDoubleBand"):
                self.assertNotIn(audit.NS + term, scope)
        existence = audit.lock.closure(self.data, audit.NS + "op_return_center")
        self.assertNotIn(audit.NS + "op_center_only", existence)
        agreement = audit.lock.closure(self.data, audit.NS + "op_center_agreement")
        self.assertIn(audit.NS + "op_return_center", agreement)
        self.assertNotIn(audit.NS + "count_image_prime", agreement)
        for root in ("op_center_landau", "op_center_agreement"):
            scope = audit.lock.closure(self.data, audit.NS + root)
            self.assertNotIn(audit.NS + "op_center_split", scope)
            self.assertNotIn(audit.NS + "op_first_row_return", scope)

    def test_strict_cube_uses_both_cases(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_prime_below")
        for name in ("op_power_square_limit", "op_single_cube", "op_donor_difference",
                     "op_donor_unequal", "op_negate_power", "op_no_cycle"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_prime_strict", "op_prime_cubic", "op_cycle_cases"):
            self.assertNotIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "op_no_cycle",
                         audit.lock.closure(self.data, audit.NS + "op_donor_triple"))

    def test_scan_uses_one_peak_without_assuming_return(self):
        for root in ("op_scan_fresh", "op_first_ratio", "op_center_ratio"):
            scope = audit.lock.closure(self.data, audit.NS + root)
            for term in ("op_batch_lower", "op_batch_ceiling", "op_peak_before", "op_peak_after",
                         "op_peak_distance", "op_fact_dvd", "op_part_miss", "op_scan_short"):
                self.assertIn(audit.NS + term, scope)
            for term in ("op_first_row_far", "op_first_row_split", "op_first_row_return",
                         "op_center_landau", "op_far"):
                self.assertNotIn(audit.NS + term, scope)
        compute = audit.lock.closure(self.data, audit.NS + "op_scan_fresh")
        for term in ("OPFirstRow", "OPCenterAgreement", "op_scan_parameters", "op_scan_ratio"):
            self.assertNotIn(audit.NS + term, compute)
        ratio = audit.lock.closure(self.data, audit.NS + "op_first_ratio")
        for term in ("op_scan_parameters", "op_scan_root", "op_scan_ratio", "op_first_row_test"):
            self.assertIn(audit.NS + term, ratio)
        self.assertNotIn(audit.NS + "OPCenterAgreement", ratio)
        self.assertIn(audit.NS + "op_center_agreement",
                      audit.lock.closure(self.data, audit.NS + "op_center_ratio"))

    def test_carries_and_even_exclusion_are_independent(self):
        bound = audit.lock.closure(self.data, audit.NS + "op_carry_bound")
        for name in ("op_orbit_carry", "op_carry_offset", "op_word_match", "op_peak_constant"):
            self.assertIn(audit.NS + name, bound)
        for name in ("OPQuarter", "op_orbit_match", "op_quarter_lift", "op_orbit_bound"):
            self.assertNotIn(audit.NS + name, bound)
        cycle = audit.lock.closure(self.data, audit.NS + "op_carry_cycle")
        for name in ("op_cycle_donor", "op_carry_bound", "op_carry_donor", "op_carry_parity",
                     "op_even_return", "op_carry_even"):
            self.assertIn(audit.NS + name, cycle)
        for name in ("op_cycle_two", "op_cycle_impossible", "op_orbit_repeat", "op_no_cycle"):
            self.assertNotIn(audit.NS + name, cycle)

    def test_the_interval_precedes_the_removed_rows(self):
        raw = audit.lock.closure(self.data, audit.NS + "op_cover_fresh")
        for name in ("op_cover_short", "op_scan_excess", "op_peak_product", "op_part_miss"):
            self.assertIn(audit.NS + name, raw)
        for name in ("OPFirstRow", "OPCenterAgreement", "op_scan_parameters", "op_scan_fresh"):
            self.assertNotIn(audit.NS + name, raw)
        first = audit.lock.closure(self.data, audit.NS + "op_cover_first")
        for name in ("op_cover_endpoint", "op_cover_fresh", "op_scan_root", "op_scan_ratio"):
            self.assertIn(audit.NS + name, first)
        self.assertNotIn(audit.NS + "OPCenterAgreement", first)
        scope = audit.lock.closure(self.data, audit.NS + "op_cover_rows")
        for name in ("op_cover_first", "op_delete_limit", "op_delete_live", "op_delete_divides",
                     "op_center_agreement", "op_first_row_whole"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_first_ratio", "op_center_ratio", "op_center_landau", "op_first_row_return"):
            self.assertNotIn(audit.NS + name, scope)

        selected = audit.lock.closure(self.data, audit.NS + "op_cover_inputs")
        self.assertIn(audit.NS + "op_column_return", selected)
        self.assertNotIn(audit.NS + "CountPrime", selected)
        motion = audit.lock.closure(self.data, audit.NS + "op_cover_motions")
        for name in ("op_cover_first", "op_cover_inputs", "op_first_row_unique", "count_image_action"):
            self.assertIn(audit.NS + name, motion)
        for name in ("op_cover_rows", "op_center_landau", "op_first_row_return"):
            self.assertNotIn(audit.NS + name, motion)

    def test_threefold_return_is_excluded_separately(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_mixed_cycle")
        for name in ("op_mixed_split", "op_repeat_third", "op_repeat_mixed", "op_third_carry",
                     "op_carry_donor", "op_mixed_high", "op_mixed_rest", "op_mixed_single",
                     "op_weight_miss"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_cycle_impossible", "op_no_cycle", "op_carry_cycle", "op_mixed_five"):
            self.assertNotIn(audit.NS + name, scope)
        scope = audit.lock.closure(self.data, audit.NS + "op_mixed_cube")
        for name in ("op_carry_cycle", "op_mixed_cycle", "op_mixed_five", "op_mixed_strict",
                     "op_power_square_limit"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_prime_strict", "op_prime_below", "op_single_cube"):
            self.assertNotIn(audit.NS + name, scope)

    def test_padding_uses_the_original_power_addition(self):
        name = audit.JOINT + "rpow_add"
        self.assertEqual(audit.supplier_name("rpow_add"), name)
        scope = audit.lock.closure(self.data, audit.NS + "op_delete_limit")
        self.assertIn(name, scope)
        self.assertNotIn(audit.NS + "rpow_add", scope)

    def test_both_table_tests_precede_prime_identification(self):
        read = audit.lock.closure(self.data, audit.NS + "op_dual_test")
        for name in ("hs_opposite_cells", "hs_pair_product", "ac_compact_unique"):
            self.assertIn(audit.JOINT + name, read)
        for name in ("op_compact_mark", "op_partner_mark", "op_dual_cube", "op_column_return"):
            self.assertIn(audit.NS + name, read)
        for name in ("CountPrime", "OPFirstRow", "op_first_row_test", "op_first_diamond"):
            self.assertNotIn(audit.NS + name, read)
        strict = audit.lock.closure(self.data, audit.NS + "op_dual_strict")
        self.assertIn(audit.NS + "op_first_row_split", strict)
        identity = audit.lock.closure(self.data, audit.NS + "op_dual_landau")
        self.assertIn(audit.NS + "count_common_multiple", identity)
        self.assertNotIn(audit.NS + "op_dual_strict", identity)
        for name in ("op_dual_test", "op_dual_landau", "op_dual_strict", "op_first_diamond"):
            self.assertIn(audit.NS + name, audit.lock.closure(self.data, audit.ENTRY))

    def test_first_mark_uses_the_order_comparison(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_first_diamond")
        for name in ("op_row_diamond", "op_pair", "op_large", "op_first_row_whole"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_dual_landau", "op_via_test", "op_via_split"):
            self.assertNotIn(audit.NS + name, scope)

    def test_unavailable_factor_precedes_the_scan(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_silent_far")
        for name in ("op_silent_size", "op_silent_block", "op_strip_factor", "op_silent_pair",
                     "op_trail_strip", "op_trail_dvd", "op_silent_join"):
            self.assertIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "op_peak_product", scope)
        peak = audit.lock.closure(self.data, audit.NS + "op_silent_peak")
        for name in ("op_silent_miss", "op_peak_product", "op_batch_lower", "crt_product_dvd"):
            self.assertIn(audit.NS + name, peak)
        self.assertNotIn(audit.NS + "op_silent_far", peak)

    def test_twice_the_cube_uses_the_five_case(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_six_cube")
        for name in ("op_five_exception", "op_five_large", "op_six_gap", "op_six_split",
                     "op_power_square_limit", "op_mixed_cycle", "op_carry_cycle"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_mixed_cube", "op_prime_below", "op_mixed_five"):
            self.assertNotIn(audit.NS + name, scope)

    def test_column_and_nonzero_readings_at_the_same_input(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_column_measures")
        for name in ("op_column_exists", "count_agreement", "op_column_omit", "count_image_action"):
            self.assertIn(audit.NS + name, scope)
        for name in ("OPFirstRow", "op_wide_input", "op_dual_test"):
            self.assertNotIn(audit.NS + name, scope)

    def test_prescribed_multiple_precedes_both_face_tests(self):
        source = audit.lock.closure(self.data, audit.NS + "op_wide_input")
        for name in ("op_split_double", "op_pascal_size", "op_cover_cube", "op_silent_far",
                     "op_stride_peak", "op_limit_cancel"):
            self.assertIn(audit.NS + name, source)
        for name in ("op_first_ratio", "op_dual_test", "op_first_row_test"):
            self.assertNotIn(audit.NS + name, source)
        scope = audit.lock.closure(self.data, audit.NS + "op_wide_motion")
        for name in ("op_wide_input", "op_dual_test", "op_wide_sides", "op_column_measures",
                     "op_wide_prior", "residue_dvd_transport", "tally_product"):
            self.assertIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "op_dual_landau", scope)

    def test_fivefold_cycle_needs_both_cases(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_quint_cycle")
        for name in ("op_quint_split", "op_quint_length", "op_quint_exact", "op_quint_period",
                     "op_quint_free", "op_quint_low"):
            self.assertIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "op_six_cube", scope)

    def test_same_product_precedes_both_residue_readings(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_grid_exists")
        for name in ("op_grid_dist_bound", "op_grid_dist_zero", "op_grid_point_small"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_grid_labels", "op_grid_face_square", "TurnRoot", "op_grid_fact"):
            self.assertNotIn(audit.NS + name, scope)
        scope = audit.lock.closure(self.data, audit.NS + "op_grid_visible")
        for name in ("op_grid_exists", "op_grid_face", "op_grid_face_square", "op_grid_total",
                     "op_grid_energy", "op_grid_fact", "op_grid_level_join", "op_grid_cancel"):
            self.assertIn(audit.NS + name, scope)

    def test_uniform_endpoint_precedes_the_two_cell_tests(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_grid_prime")
        for name in ("op_grid_visible", "op_grid_cost", "op_grid_threshold", "op_grid_window",
                     "op_grid_extend", "op_stride_peak", "op_cover_cube"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_silent_far", "op_wide_prime", "op_dual_test", "op_first_row_test"):
            self.assertNotIn(audit.NS + name, scope)
        motion = audit.lock.closure(self.data, audit.NS + "op_grid_motion")
        for name in ("op_grid_prime", "op_dual_test", "op_wide_ratio", "op_first_row_whole"):
            self.assertIn(audit.NS + name, motion)

    def test_triple_cube_requires_both_branches(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_seven_cube")
        for name in ("op_seven_split", "op_seven_factor", "op_seven_gap", "op_seven_unit",
                     "op_seven_base", "op_quint_min", "op_seven_compare"):
            self.assertIn(audit.NS + name, scope)

    def test_seven_contribution_and_both_lengths(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_nine_cube")
        for name in ("op_hept_split", "op_hept_exact", "op_hept_short", "op_hept_long",
                     "op_hept_min", "op_nine_gap", "op_nine_more", "op_nine_single", "op_three_powers"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_seven_strict", "op_seven_cube", "op_inside_batch"):
            self.assertNotIn(audit.NS + name, scope)

    def test_two_independent_grid_directions(self):
        miss = audit.lock.closure(self.data, audit.NS + "op_inside_miss")
        full = audit.lock.closure(self.data, audit.NS + "op_inside_full")
        for name in ("op_inside_digit", "op_inside_gap", "op_cell_avoid"):
            self.assertIn(audit.NS + name, miss)
            self.assertNotIn(audit.NS + name, full)
        for name in ("op_inside_weight", "op_inside_compare", "op_grid_total"):
            self.assertIn(audit.NS + name, full)
            self.assertNotIn(audit.NS + name, miss)
        for name in ("op_inside_batch", "op_inside_quotient"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            for step in ("op_inside_miss", "op_inside_full", "op_cell_batch",
                         "op_inside_batch_bound", "op_cell_bulk_hit", "op_batch_include"):
                self.assertIn(audit.NS + step, scope)

    def test_the_same_mark_on_both_grids(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_inside_motion")
        for name in ("op_grid_motion", "op_dual_test", "op_cell_prior", "op_cell_absorb",
                     "op_cofactor_gcd", "op_inside_small", "op_inside_own", "op_grid_exists",
                     "op_wide_agreement", "op_column_measures", "op_column_exists", "count_agreement"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_inside_landau", "op_inside_batch", "op_dual_landau"):
            self.assertNotIn(audit.NS + name, scope)
        scope = audit.lock.closure(self.data, audit.NS + "op_inside_landau")
        for name in ("op_grid_motion", "op_inside_motion", "op_unbounded"):
            self.assertNotIn(audit.NS + name, scope)

    def test_ninefold_and_elevenfold_branches(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_quad_cube")
        for name in ("op_tri_split", "op_tri_rest", "op_tri_pair", "op_tri_correction",
                     "op_tri_cycle", "op_quad_eleven", "op_quad_nonunit", "op_quad_half"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_nine_cube", "op_nine_strict", "op_lift_batch_motion"):
            self.assertNotIn(audit.NS + name, scope)

    def test_one_shift_for_all_marks(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_lift_batch_all")
        for name in ("op_lock_exists", "crt_exists", "op_lock_line_norm", "op_lock_line_product",
                     "op_single_root", "op_lift_batch_square", "op_lift_batch_step", "op_large"):
            self.assertIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "op_grid_motion", scope)

    def test_unconditional_marks_and_landau_identification(self):
        marks = audit.lock.closure(self.data, audit.NS + "op_lift_batch_motion")
        test = audit.lock.closure(self.data, audit.NS + "op_lift_batch_landau")
        for name in ("op_grid_motion", "op_dual_test", "op_short_cover", "op_column_omit"):
            self.assertIn(audit.NS + name, marks)
        for name in ("op_lift_batch_read", "op_lift_batch_exists"):
            self.assertIn(audit.NS + name, marks)
            self.assertIn(audit.NS + name, test)
        self.assertNotIn(audit.NS + "op_lift_batch_landau", marks)
        self.assertNotIn(audit.NS + "op_grid_motion", test)

    def test_seven_separates_growth_length_and_gap(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_sept_limit")
        for name in ("op_stair_multiplier", "op_sept_scan", "op_sept_length_order",
                     "op_sept_gap_limit", "op_sept_repeat", "op_sept_growth", "op_sept_nine"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_quad_cube", "op_stair_limit"):
            self.assertNotIn(audit.NS + name, scope)

    def test_six_requires_both_readings(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_stair_limit")
        for name in ("op_hex_special", "op_hex_return", "op_stair_square", "op_return_order",
                     "op_stair_six", "op_stair_residual", "op_stair_multiplier", "op_multiplier_six"):
            self.assertIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "op_quad_cube", scope)

    def test_common_hit_and_first_step_are_separate(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_many_motion")
        for name in ("op_grid_mass", "op_many_supply", "op_crowd_band", "op_crowd_join",
                     "op_many_joint", "op_many_mark", "op_lift_batch_step", "op_dual_test"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_lift_batch_landau", "op_dual_landau", "op_unbounded"):
            self.assertNotIn(audit.NS + name, scope)

    def test_two_labels_and_three_indices(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_many_cross")
        for name in ("op_many_supply", "op_crowd_fan_prune", "op_many_label",
                     "op_near_gap", "op_near_sum", "op_near_three", "op_short_cover"):
            self.assertIn(audit.NS + name, scope)
        gap = audit.lock.closure(self.data, audit.NS + "op_near_three")
        self.assertNotIn(audit.NS + "op_many_supply", gap)
        self.assertNotIn(audit.NS + "op_near_three",
                         audit.lock.closure(self.data, audit.NS + "op_many_fan"))

    def test_nine_needs_both_square_donors_and_a_length(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_nona_limit")
        for name in ("op_tri_split", "op_nona_pair_limit", "op_nona_side", "op_sept_gap_limit",
                     "op_nona_four", "op_nona_length_two", "op_nona_length_order", "op_stair_square",
                     "op_nona_growth", "op_nona_repeat", "op_sept_nine", "op_nona_multiplier"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_sept_limit", "op_quad_cube"):
            self.assertNotIn(audit.NS + name, scope)

    def test_strict_avoidance_and_unit_test_are_independent_of_landau(self):
        family = audit.lock.closure(self.data, audit.NS + "op_nest_almost")
        for name in ("op_many_family", "op_nest_gather", "op_nest_collision", "op_nest_sparse"):
            self.assertIn(audit.NS + name, family)
        for root in ("op_nest_almost", "op_nest_block", "op_nest_motion"):
            scope = audit.lock.closure(self.data, audit.NS + root)
            for name in ("op_nest_prime", "op_nest_landau", "op_dual_landau"):
                self.assertNotIn(audit.NS + name, scope)
        unit = audit.lock.closure(self.data, audit.NS + "op_nest_unit")
        for name in ("op_nest_threshold_cases", "op_nest_threshold_unique", "op_single_root"):
            self.assertIn(audit.NS + name, unit)
        self.assertNotIn(audit.NS + "op_many_supply", unit)

    def test_block_requires_the_same_index_as_the_cofactor(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_nest_block")
        for name in ("op_nest_index", "op_nest_index_unique", "op_near_three", "op_crowd_fan",
                     "op_nest_dodge_two", "op_nest_read", "op_nest_supply"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_nest_sparse", "op_many_cross"):
            self.assertNotIn(audit.NS + name, scope)

    def test_prime_multiplier_has_exactly_two_copies(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_prime_scale_exact")
        for name in ("op_prime_scale_order", "op_prime_scale_short", "op_prime_scale_complement",
                     "op_return_order", "op_prime_scale_step", "op_prime_scale_base", "op_local_factor"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_sept_length_root", "op_sept_nine", "op_nona_limit"):
            self.assertNotIn(audit.NS + name, scope)

    def test_half_length_gives_opposite_bounds_on_one_quotient(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_span_not_prime")
        for name in ("op_prime_scale_exact", "op_span_order", "op_span_odd", "op_span_root",
                     "op_double_special_product", "op_span_five", "op_span_product",
                     "op_span_other", "op_span_price", "op_span_donor", "op_stair_square",
                     "op_span_cost", "op_span_growth", "op_twelve_bound"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_nona_multiplier", "op_sept_nine", "op_nona_limit"):
            self.assertNotIn(audit.NS + name, scope)
        composite = audit.lock.closure(self.data, audit.NS + "op_span_composite")
        for name in ("op_span_not_prime", "op_nona_multiplier", "count_prime_factor", "op_completion"):
            self.assertIn(audit.NS + name, composite)

    def test_fixed_width_preserves_the_mark_and_stops_below_the_unit_test(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_space_window")
        for name in ("op_space_width", "op_space_width_batch", "op_nest_fan", "op_nest_index",
                     "op_nest_index_unique", "op_space_pair_shift", "op_near_three", "op_space_strip",
                     "op_space_pick_high", "op_space_pick_low", "op_space_choose", "op_space_above",
                     "op_space_far", "op_space_interval", "op_nest_sharp"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_nest_almost", "op_nest_landau", "op_nest_prime", "op_nest_block",
                     "op_dual_landau"):
            self.assertNotIn(audit.NS + name, scope)

    def test_ten_splits_at_the_same_exceptional_block(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_deca_ten")
        for name in ("op_shape", "op_deca_split", "op_deca_five_source", "op_missing_three",
                     "op_deca_five", "op_deca_back_block", "op_deca_back_rest", "op_hex_half",
                     "op_deca_impossible", "op_deca_back_ten"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_span_not_prime", "op_hex_return", "op_nona_multiplier", "op_deca_limit_even"):
            self.assertNotIn(audit.NS + name, scope)
        limit = audit.lock.closure(self.data, audit.NS + "op_deca_limit")
        for name in ("op_nona_multiplier", "op_deca_ten", "op_span_not_prime", "op_deca_limit_even",
                     "op_deca_limit_odd", "op_deca_multiplier", "op_deca_full"):
            self.assertIn(audit.NS + name, limit)
        self.assertNotIn(audit.NS + "op_nona_limit", limit)

    def test_repetitions_after_the_width_do_not_assume_an_exact_return(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_chorus_window")
        for name in ("op_space_width", "op_chorus_block", "op_chorus_fan", "op_crowd_fan_prune",
                     "op_nest_supply", "op_space_choose", "op_space_interval", "op_chorus_joint_mark",
                     "op_many_joint", "op_lift_batch_exists", "op_lift_batch_step", "op_chorus_pack"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_chorus_compare", "op_chorus_motion", "op_chorus_return", "op_chorus_together",
                     "op_nest_fan", "op_nest_landau", "op_dual_landau", "op_nest_prime"):
            self.assertNotIn(audit.NS + name, scope)

    def test_comparison_applies_to_the_original_motion_and_each_repeated_mark(self):
        for root in ("op_chorus_motion", "op_chorus_return"):
            scope = audit.lock.closure(self.data, audit.NS + root)
            for name in ("op_chorus_hit", "op_chorus_compare", "OPChorusHit", "OPChorusEntry", "op_large"):
                self.assertIn(audit.NS + name, scope)
            self.assertNotIn(audit.NS + "op_chorus_window", scope)
        common = audit.lock.closure(self.data, audit.NS + "op_chorus_common")
        for name in ("op_chorus_hit", "op_chorus_together", "op_chorus_norms", "op_nest_same"):
            self.assertIn(audit.NS + name, common)
        self.assertNotIn(audit.NS + "op_chorus_compare", common)

    def test_fourteen_uses_the_same_square_and_reading(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_fort_miss")
        for name in ("op_fort_split", "op_shape", "op_fort_back_factor", "op_fort_length_order",
                     "op_stair_square", "op_fort_bound", "op_sept_growth", "op_fort_length_cube"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_deca_multiplier", "op_fort_sum", "op_sept_miss"):
            self.assertNotIn(audit.NS + name, scope)
        limit = audit.lock.closure(self.data, audit.NS + "op_fort_limit")
        for name in ("op_deca_multiplier", "op_fort_miss", "op_fort_sum", "op_fort_pair",
                     "op_fort_full", "op_fort_compare", "op_completion", "op_fort_tail"):
            self.assertIn(audit.NS + name, limit)
        self.assertNotIn(audit.NS + "op_deca_limit", limit)

    def test_prime_exclusions_keep_the_original_block(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_sift_window")
        for name in ("OPSiftBudget", "op_sift_thin_sum", "op_sift_cost_two", "op_sift_filter",
                     "op_sift_fan", "op_nest_supply", "op_space_choose", "op_chorus_joint",
                     "op_nest_sharp", "op_sift_pack", "op_chorus_joint_mark"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_chorus_window", "op_sift_after", "op_nest_prime"):
            self.assertNotIn(audit.NS + name, scope)
        supply = audit.lock.closure(self.data, audit.NS + "op_sift_list_scale")
        self.assertIn(audit.NS + "op_sift_list", supply)
        self.assertNotIn(audit.NS + "op_sift_filter", supply)
        result = audit.lock.closure(self.data, audit.NS + "op_sift_after")
        for name in ("op_chorus_hit", "op_nest_same", "count_prime_factor", "op_large"):
            self.assertIn(audit.NS + name, result)
        self.assertNotIn(audit.NS + "op_sift_window", result)

    def test_one_three_uses_the_forced_prime_class(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_quin_obstruction")
        for name in ("op_donor_three_class", "op_quin_class_source", "op_quin_class_general",
                     "op_quin_force", "op_quin_gap", "op_quin_part", "op_quin_shared",
                     "op_coprime_product", "op_square_read", "op_triple_class", "op_span_split"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_quin_class_five", "op_fort_multiplier", "op_quin_seventeen"):
            self.assertNotIn(audit.NS + name, scope)
        bound = audit.lock.closure(self.data, audit.NS + "op_quin_limit")
        for name in ("op_fort_multiplier", "op_quin_exclude", "op_quin_seventeen",
                     "op_quin_obstruction", "op_span_not_prime", "op_quin_sum", "op_fort_compare"):
            self.assertIn(audit.NS + name, bound)
        self.assertNotIn(audit.NS + "op_fort_limit", bound)

    def test_eighteen_uses_both_blocks_and_the_same_length(self):
        scope = audit.lock.closure(self.data, audit.NS + "op_oct_miss")
        for name in ("op_oct_cases", "op_oct_return", "op_oct_length_two", "op_oct_length_four",
                     "op_power_length_order", "op_oct_triple_return", "op_oct_residual", "op_oct_five",
                     "op_tri_take", "op_sept_gap_limit", "op_stair_square", "op_sept_growth"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_quin_multiplier", "op_fort_miss", "op_oct_nineteen"):
            self.assertNotIn(audit.NS + name, scope)
        limit = audit.lock.closure(self.data, audit.NS + "op_oct_limit")
        for name in ("op_oct_miss", "op_oct_nineteen", "op_oct_multiplier", "op_oct_sum",
                     "op_fort_compare", "op_quin_multiplier", "op_span_not_prime"):
            self.assertIn(audit.NS + name, limit)
        self.assertNotIn(audit.NS + "op_quin_sum", limit)

    def test_distance_readings_do_not_presuppose_the_cofactor(self):
        for name in ("OPSpacingAt", "OPSpacingPair", "OPSpacingTriangle"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            for forbidden in ("CountPrime", "CountGCD", "CountCoprime", "OPChorusHit", "OPNestRead"):
                self.assertNotIn(audit.NS + forbidden, scope)
        for first, second in (("op_spacing_exists", "op_spacing_read"),
                              ("op_spacing_triangle_exists", "op_spacing_triangle_read")):
            exists = audit.lock.closure(self.data, audit.NS + first)
            measure = audit.lock.closure(self.data, audit.NS + second)
            self.assertNotIn(audit.NS + second, exists)
            self.assertNotIn(audit.NS + first, measure)
            self.assertIn(audit.NS + "op_row_strip", exists)
            self.assertIn(audit.NS + "op_gap_product", measure)
            self.assertIn(audit.NS + "op_cofactor_gcd", measure)
        scope = audit.lock.closure(self.data, audit.NS + "op_spacing_after")
        for name in ("op_spacing_gcd", "op_spacing_triple", "op_spacing_last",
                     "op_spacing_triangle_exists", "op_spacing_exists", "op_sift_after"):
            self.assertIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "op_nest_landau", scope)

    def test_two_independent_multiplier_obstructions(self):
        seven = audit.lock.closure(self.data, audit.NS + "op_class_seven_obstruction")
        eleven = audit.lock.closure(self.data, audit.NS + "op_class_eleven_miss")
        for term in ("op_class_seven_source", "op_class_seven_miss", "op_class_seven_single",
                     "op_power_length_order", "op_quin_force"):
            self.assertIn(audit.NS + term, seven)
        for term in ("op_class_eleven_block", "op_class_eleven_back", "op_class_eleven_half",
                     "op_fort_back_rest", "op_hex_half"):
            self.assertIn(audit.NS + term, eleven)
        self.assertNotIn(audit.NS + "op_class_eleven_miss", seven)
        self.assertNotIn(audit.NS + "op_class_seven_obstruction", eleven)
        limit = audit.lock.closure(self.data, audit.NS + "op_class_limit")
        self.assertTrue(seven <= limit and eleven <= limit)
        for term in ("op_class_twenty_three", "op_class_multiplier", "op_completion", "op_fort_compare"):
            self.assertIn(audit.NS + term, limit)
        self.assertNotIn(audit.NS + "op_oct_sum", limit)

    def test_distance_contact_and_minimization_are_independent(self):
        measure = audit.lock.closure(self.data, audit.NS + "OPDistanceContact")
        for term in ("OPContactMinimum", "OPContactFactor", "OPDivisorContact", "CountGCD"):
            self.assertNotIn(audit.NS + term, measure)
        compare = audit.lock.closure(self.data, audit.NS + "op_contact_distances")
        minimum = audit.lock.closure(self.data, audit.NS + "op_contact_minimum")
        for term in ("op_spacing_exists", "op_spacing_triangle_exists", "op_contact_distance_tests"):
            self.assertIn(audit.NS + term, compare)
            self.assertNotIn(audit.NS + term, minimum)
        for term in ("op_contact_cut", "op_contact_insert", "op_contact_least", "op_contact_push"):
            self.assertIn(audit.NS + term, minimum)
            self.assertNotIn(audit.NS + term, compare)
        window = audit.lock.closure(self.data, audit.NS + "op_contact_window")
        self.assertTrue(minimum <= window and compare <= window)
        for term in ("op_contact_decide", "op_contact_bounds", "op_contact_strict", "op_contact_miss"):
            self.assertIn(audit.NS + term, window)
        for term in ("op_sift_window", "op_nest_prime", "op_nest_landau"):
            self.assertNotIn(audit.NS + term, window)

    def test_fivefold_return_and_square_multiplier_use_independent_readings(self):
        length = audit.lock.closure(self.data, audit.NS + "op_fifth_length_general")
        signs = audit.lock.closure(self.data, audit.NS + "op_fifth_obstruction")
        for name in ("op_fifth_length_root", "op_fifth_length_return", "op_return_order"):
            self.assertIn(audit.NS + name, length)
            self.assertNotIn(audit.NS + name, signs)
        for name in ("op_fifth_plus_gap", "op_fifth_minus_gap", "op_fifth_turn",
                     "op_fifth_product", "op_fifth_class", "op_fifth_pick"):
            self.assertIn(audit.NS + name, signs)
            self.assertNotIn(audit.NS + name, length)
        exclude = audit.lock.closure(self.data, audit.NS + "op_fifth_exclude")
        self.assertTrue(length <= exclude and signs <= exclude)
        self.assertNotIn(audit.NS + "op_class_multiplier", exclude)
        limit = audit.lock.closure(self.data, audit.NS + "op_fifth_limit")
        self.assertTrue(exclude <= limit)
        self.assertIn(audit.NS + "op_class_multiplier", limit)
        self.assertNotIn(audit.NS + "op_class_sum", limit)

    def test_root_supply_and_first_encounter_comparison(self):
        roots = audit.lock.closure(self.data, audit.NS + "op_fork_count")
        half = audit.lock.closure(self.data, audit.NS + "op_fork_even")
        history = audit.lock.closure(self.data, audit.NS + "op_fork_history")
        for name in ("op_fork_prime", "op_fork_project", "op_fork_lift", "op_fork_double"):
            self.assertIn(audit.NS + name, roots)
            self.assertNotIn(audit.NS + name, history)
        for name in ("op_fork_even_double", "op_fork_row_unique", "op_fork_even_rows"):
            self.assertIn(audit.NS + name, half)
            self.assertNotIn(audit.NS + name, roots)
        for name in ("op_fork_mark", "op_fork_rare", "op_first_row_test", "op_earlier"):
            self.assertIn(audit.NS + name, history)
            self.assertNotIn(audit.NS + name, roots)
        contact = audit.lock.closure(self.data, audit.NS + "op_fork_contact")
        self.assertTrue(roots <= contact and half <= contact and history <= contact)
        self.assertIn(audit.NS + "op_contact_minimum", contact)
        self.assertIn(audit.NS + "op_fork_first", contact)
        window = audit.lock.closure(self.data, audit.NS + "op_fork_window")
        self.assertTrue(contact <= window)
        self.assertIn(audit.NS + "op_contact_distances", window)
        for name in ("op_nest_landau", "op_sift_window", "op_contact_window"):
            self.assertNotIn(audit.NS + name, window)

    def test_five_exponent_and_its_two_shorter_readings(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        balance = proof("op_five_balance")
        for name in ("op_five_supply_prime", "op_power_length_order", "op_five_tally",
                     "op_fifth_half", "op_fifth_signs", "op_supplies"):
            self.assertIn(audit.NS + name, balance)
        three = proof("op_five_thirty_length")
        five = proof("op_five_eleven_length")
        self.assertIn(audit.NS + "op_low_prime", three)
        self.assertIn(audit.NS + "op_class_eleven_distinct", five)
        for name in ("op_five_family", "op_five_sixth"):
            target = proof(name)
            self.assertTrue(three <= target and five <= target and balance <= target)
        self.assertNotIn(audit.NS + "op_five_thirty_read", five | balance)
        self.assertNotIn(audit.NS + "op_five_eleven_read", three | balance)
        self.assertNotIn(audit.NS + "op_fifth_exclude", proof("op_five_sixth"))

    def test_three_norm_supply_and_two_directions(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        supply = proof("op_trio_gather")
        forward = proof("op_trio_forward")
        back = proof("op_trio_back")
        self.assertIn(audit.NS + "op_nest_almost", supply)
        self.assertIn(audit.NS + "op_nest_prime", forward)
        self.assertIn(audit.NS + "op_trio_miss", forward)
        self.assertNotIn(audit.NS + "op_nest_prime", supply | back)
        self.assertNotIn(audit.NS + "op_nest_almost", forward | back)
        for name in ("op_trio_small", "op_trio_power", "op_trio_simple", "op_trio_bound",
                     "op_trio_least", "op_trio_lift", "op_trio_roots", "op_trio_marks"):
            self.assertIn(audit.NS + name, back & supply)
            self.assertNotIn(audit.NS + name, forward)
        window = proof("OPTrioWindow")
        for name in ("OPNestRead", "OPContactMinimum", "OPTrioExact", "CountGCD", "OPRowProduct"):
            self.assertNotIn(audit.NS + name, window)
        self.assertTrue(forward | back <= proof("op_trio_landau"))

    def test_one_multiplier_and_the_full_power_descent(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        pure = proof("op_share_pure")
        descent = proof("op_share_descent")
        bound = proof("op_share_limit")
        self.assertTrue(pure | descent | proof("op_share_perfect") <= bound)
        for name in ("op_share_pure_return", "op_share_pure_split", "op_assemble_square"):
            self.assertIn(audit.NS + name, pure)
            self.assertNotIn(audit.NS + name, descent)
        for name in ("op_share_donor", "op_share_half", "op_share_lift", "op_share_join"):
            self.assertIn(audit.NS + name, descent)
            self.assertNotIn(audit.NS + name, pure)
        self.assertNotIn(audit.NS + "op_completion", pure | descent)
        self.assertIn(audit.NS + "op_fifth_multiplier", bound)
        self.assertNotIn(audit.NS + "op_share_limit", proof("OPShareSource"))

    def test_squarefree_supply_before_the_three_norm_test(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        tail = proof("op_clean_tail")
        window = proof("op_clean_window")
        family = proof("op_clean_gather")
        self.assertTrue(tail <= window <= family <= proof("op_clean_far"))
        for name in ("op_clean_thin_gap", "op_clean_thin_sum", "op_clean_cost_two",
                     "op_clean_charge", "op_clean_join"):
            self.assertIn(audit.NS + name, tail)
        for name in ("op_clean_decide", "op_clean_filter", "op_space_choose", "op_chorus_joint"):
            self.assertIn(audit.NS + name, window)
            self.assertNotIn(audit.NS + name, tail)
        for name in ("op_clean_norm", "op_trio_marks"):
            self.assertIn(audit.NS + name, family)
            self.assertNotIn(audit.NS + name, window)
        for name in ("OPSiftBudget", "op_trio_landau", "op_nest_prime", "op_share_limit"):
            self.assertNotIn(audit.NS + name, family)
        self.assertNotIn(audit.NS + "OPNestHit", proof("OPClean"))

    def test_uniform_power_threshold_from_both_returns(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        mixed = proof("op_cap_mixed")
        fixed = proof("op_cap_fixed")
        transfer = proof("op_cap_transfer")
        self.assertTrue(mixed | proof("op_share_limit") | proof("op_cap_short") <= fixed)
        self.assertTrue(fixed | transfer <= proof("op_cap_beyond"))
        for name in ("op_cap_fold", "op_cap_return_pair", "op_cap_prime", "op_cap_adjacent"):
            self.assertIn(audit.NS + name, mixed)
            self.assertNotIn(audit.NS + name, proof("op_cap_short") | transfer)
        self.assertNotIn(audit.NS + "op_share_limit", mixed | transfer | proof("OPCapAt"))

    def test_size_existence_and_single_input_criterion(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        scan = proof("op_log_window")
        powers = proof("op_log_power")
        decision = proof("op_solo_marks")
        self.assertTrue(scan <= powers)
        self.assertTrue(decision <= proof("op_solo_gather"))
        for name in ("op_log_scan", "op_clean_fan", "op_log_mark", "op_log_copy"):
            self.assertIn(audit.NS + name, scan)
            self.assertNotIn(audit.NS + name, decision)
        for name in ("op_solo_local_pair", "op_solo_select", "op_solo_row", "op_solo_miss"):
            self.assertIn(audit.NS + name, decision)
            self.assertNotIn(audit.NS + name, powers)
        for name in ("OPClean", "OPNestRead", "CountGCD"):
            self.assertNotIn(audit.NS + name, proof("OPSoloRow"))
        self.assertNotIn(audit.NS + "op_solo_select", proof("op_solo_forward"))
        self.assertNotIn(audit.NS + "op_nest_prime", proof("op_solo_back") | powers)
        self.assertNotIn(audit.NS + "op_log_window", proof("op_solo_landau"))

    def test_distinct_rows_force_a_bound_without_the_cubic_hypothesis(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        cap = proof("op_isolate_few")
        step = proof("op_isolate_step")
        self.assertTrue(step <= cap)
        self.assertTrue(proof("op_tail_point") | proof("op_isolate_cut") <= step)
        self.assertTrue(proof("op_isolate_small") | proof("op_isolate_halves") <= step)
        self.assertTrue(proof("op_tail_cases") | cap <= proof("op_isolate_many"))
        for name in ("op_cap_beyond", "op_scale_linear", "op_focus_read", "op_isolate_once"):
            self.assertNotIn(audit.NS + name, cap)
        self.assertNotIn(audit.NS + "op_isolate_few", proof("op_isolate_once"))
        self.assertNotIn(audit.NS + "op_tail_small", step)
        self.assertNotIn(audit.NS + "OPFew", proof("op_tail_rows"))

    def test_full_powers_and_the_same_donor(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        local = proof("op_focus_read")
        many = proof("op_focus_many")
        self.assertTrue(proof("op_scale_linear") | proof("op_scale_remainder") <= local)
        self.assertTrue(local | proof("op_isolate_few") | proof("op_cap_beyond") <= many)
        self.assertTrue(proof("op_pure_tail") | proof("op_focus_length") <= many)
        self.assertTrue(many | proof("op_focus_predecessor") <= proof("op_focus_cube"))
        for name in ("op_cap_beyond", "op_isolate_step", "op_pure_tail", "op_focus_length"):
            self.assertNotIn(audit.NS + name, local)
        self.assertNotIn(audit.NS + "op_scale_bound", local)
        self.assertNotIn(audit.NS + "OPFocus", proof("op_focus_length"))

    def test_exact_prime_sum_requires_both_growth_and_prime_length(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        exact = proof("op_focus_exact")
        combined = proof("op_focus_return")
        self.assertTrue(proof("op_focus_count") | proof("op_focus_growth") <= exact)
        self.assertTrue(proof("op_focus_prime") | proof("op_focus_unit") <= exact)
        self.assertTrue(exact | proof("op_focus_many") | proof("op_focus_rest") <= combined)
        self.assertNotIn(audit.NS + "op_focus_rest", exact)
        self.assertNotIn(audit.NS + "op_focus_many", exact)
        self.assertNotIn(audit.NS + "op_focus_exact", proof("op_focus_rest"))

    def test_rough_cofactor_without_a_unit_premise(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        supply = proof("op_rough_window")
        self.assertTrue(supply <= proof("op_rough_far"))
        self.assertTrue(proof("op_short_cover") | proof("op_column_omit") <= supply)
        self.assertTrue(proof("op_log_scan") | proof("op_log_blocks") <= supply)
        for name in ("op_solo_marks", "op_solo_landau", "op_isolate_step", "op_focus_cube"):
            self.assertNotIn(audit.NS + name, supply)
        self.assertNotIn(audit.NS + "op_rough_window", proof("op_solo_landau"))

    def test_two_returns_control_the_prime_length(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        limit = proof("op_orbit_limit")
        self.assertTrue(proof("op_orbit_rect") | proof("op_orbit_unique") <= limit)
        self.assertTrue(proof("op_orbit_raise") | proof("op_orbit_reduce") <= limit)
        self.assertTrue(limit | proof("op_orbit_sum") <= proof("op_orbit_mark"))
        long = proof("op_orbit_long")
        self.assertTrue(proof("op_orbit_mark") | proof("op_orbit_inject") <= long)
        self.assertTrue(proof("op_orbit_unlabel") | proof("op_exact_base") <= long)
        self.assertNotIn(audit.NS + "op_focus_return", long)
        self.assertTrue(long | proof("op_focus_return") <= proof("op_orbit_far"))

    def test_odd_part_uses_the_actual_residual_scan(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        common = proof("op_residue_parts")
        self.assertTrue(proof("op_residue_split") | proof("op_residue_tail") <= common)
        self.assertTrue(proof("op_residue_gap") | proof("op_residue_small") <= common)
        self.assertTrue(common | proof("op_square_read") <= proof("op_residue_bound"))
        self.assertTrue(proof("op_residue_exact") <= proof("op_orbit_far"))
        self.assertNotIn(audit.NS + "op_orbit_limit", common)

    def test_first_branch_does_not_assume_a_unit(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        branch = proof("op_first_branch")
        link = proof("op_first_link")
        family = proof("op_first_family")
        self.assertTrue(proof("op_single_root") | proof("op_space_above") <= branch)
        self.assertTrue(branch | link | proof("op_rough_window") <= family)
        self.assertTrue(proof("op_contact_least") | proof("op_first_common") <= family)
        self.assertNotIn(audit.NS + "op_first_branch", link)
        self.assertNotIn(audit.NS + "op_rough_window", branch)
        self.assertNotIn(audit.NS + "op_solo_landau", family)

    def test_shifted_product_uses_both_kinds_of_prime(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        fixed = proof("op_shift_fixed")
        charge = proof("op_shift_charge")
        self.assertNotIn(audit.NS + "op_shift_charge", fixed)
        self.assertNotIn(audit.NS + "op_shift_fixed", charge)
        self.assertTrue(proof("op_shift_peak") | proof("op_shift_sum") <= charge)
        self.assertTrue(fixed | charge | proof("op_shift_cover") <= proof("op_shift_prime"))
        self.assertTrue(proof("op_shift_prime") | proof("op_prescribe") <= proof("op_shift_parent"))

    def test_first_input_construction_and_necessity(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        self.assertNotIn(audit.NS + "op_shift_root", proof("OPShiftPath"))
        self.assertTrue(proof("op_shift_lift") <= proof("op_shift_path"))
        self.assertTrue(proof("op_shift_unique") | proof("op_shift_root") <= proof("op_shift_depth"))
        self.assertTrue(proof("op_dichotomy") <= proof("op_shift_origin"))
        self.assertTrue(proof("op_shift_origin") <= proof("op_shift_landau"))
        for name in ("op_shift_depth", "op_shift_origin", "op_shift_landau"):
            self.assertNotIn(audit.NS + "op_shift_parent", proof(name))

    def test_length_drop_and_uniform_exponent_bound(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        length = proof("op_orbit_length")
        self.assertTrue(proof("op_orbit_unit_length") | proof("op_orbit_sign") <= length)
        self.assertTrue(proof("op_orbit_ratio") | proof("op_orbit_unequal") <= length)
        uniform = proof("op_orbit_uniform")
        self.assertTrue(length | proof("op_orbit_mark") <= uniform)
        self.assertNotIn(audit.NS + "op_orbit_far", uniform)
        self.assertNotIn(audit.NS + "op_orbit_length", proof("op_orbit_drop"))
        self.assertTrue(uniform | proof("op_orbit_drop") | proof("op_orbit_far")
                        <= proof("op_orbit_tail"))

    def test_all_remaining_prime_powers(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        small, cut = proof("op_mixed_small"), proof("op_mixed_cut")
        self.assertNotIn(audit.NS + "op_mixed_prime", small)
        self.assertNotIn(audit.NS + "op_mixed_part", cut)
        common = proof("op_mixed_common")
        self.assertTrue(small | cut | proof("op_mixed_sign") | proof("op_mixed_part") <= common)
        rows = proof("op_mixed_rows")
        self.assertTrue(common | proof("op_mixed_factor") | proof("op_scan_longer") <= rows)
        self.assertNotIn(audit.NS + "op_orbit_far", rows)
        sep = proof("op_mixed_separation")
        self.assertTrue(rows | proof("op_orbit_far") | proof("op_mixed_other") <= sep)
        self.assertNotIn(audit.NS + "op_orbit_tail", sep)

    def test_prescribed_divisor_and_large_prime_are_separate(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        adjusted = proof("op_exact_adjust")
        free = proof("op_exact_free")
        extended = proof("op_exact_extend")
        self.assertNotIn(audit.NS + "op_shift_lift", adjusted | free)
        self.assertNotIn(audit.NS + "op_exact_adjust", free | extended)
        self.assertTrue(proof("op_shift_lift") <= extended)
        self.assertTrue(adjusted | free | extended | proof("op_exact_gcd")
                        <= proof("op_exact_transfer"))

    def test_construct_split_before_testing_primality(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        self.assertNotIn(audit.NS + "op_exact_transfer", proof("OPExactJoint"))
        self.assertTrue(proof("op_exact_transfer") <= proof("op_exact_pair"))
        split = proof("op_exact_split")
        self.assertNotIn(audit.NS + "OPExactJoint", split)
        self.assertTrue(proof("op_exact_pair") | proof("op_exact_proper") <= split)
        self.assertTrue(split | proof("op_dichotomy") <= proof("op_exact_decide"))
        result = proof("op_exact_landau")
        self.assertTrue(proof("op_exact_decide") | proof("op_square_odd") <= result)
        self.assertNotIn(audit.NS + "op_shift_landau", result)

    def test_gap_multiplier_uses_the_same_cube(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        gap, product = proof("op_cubic_gap"), proof("op_cubic_product")
        lower = proof("op_cubic_lower")
        self.assertTrue(proof("op_geometric") <= gap)
        self.assertNotIn(audit.NS + "op_cubic_gap", product | lower)
        self.assertNotIn(audit.NS + "op_mixed_far", gap | product | lower)
        self.assertTrue(gap | product | lower | proof("op_quad_cube") | proof("op_mixed_far")
                        <= proof("op_cubic_far"))
        self.assertTrue(proof("op_cubic_far") <= proof("op_cubic_uniform"))

    def test_prime_multiplier_exclusion_before_threshold(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        length, miss = proof("op_raise_length"), proof("op_raise_miss")
        self.assertTrue(proof("op_raise_turn") | proof("op_donor_three_length") <= length)
        self.assertNotIn(audit.NS + "op_hept_return", length | miss)
        cycle, selected = proof("op_raise_cycle"), proof("op_raise_select")
        self.assertTrue(length | miss | proof("op_hept_return") | proof("op_raise_high") <= cycle)
        self.assertNotIn(audit.NS + "op_raise_eleven", cycle | selected)
        self.assertTrue(proof("op_mixed_far") | proof("op_raise_nine") <= selected)
        self.assertNotIn(audit.NS + "op_cubic_far", selected)
        far = proof("op_raise_far")
        self.assertTrue(cycle | selected | proof("op_raise_eleven") <= far)
        self.assertTrue(far <= proof("op_raise_uniform"))

    def test_short_edges_never_assume_path_supply(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        read, unique = proof("op_close_read"), proof("op_close_unique")
        self.assertTrue(proof("op_first_gcd") | proof("op_close_step") <= read)
        self.assertNotIn(audit.NS + "op_close_step", unique)
        self.assertTrue(read | unique <= proof("op_close_next"))
        block = proof("op_close_block")
        self.assertTrue(proof("op_close_cover") | proof("op_close_unit") <= block)
        self.assertNotIn(audit.NS + "op_close_read", block)
        path = proof("op_close_path_bounds")
        self.assertTrue(proof("op_close_four") | block | read | unique <= path)
        self.assertNotIn(audit.NS + "op_shift_path", path)

    def test_later_contact_exists_before_decision(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        exists, unique = proof("op_ahead_next"), proof("op_ahead_unique")
        self.assertTrue(proof("op_ahead_first") <= exists)
        self.assertNotIn(audit.NS + "op_ahead_first", unique)
        witness, prime = proof("op_ahead_witness"), proof("op_ahead_prime")
        self.assertNotIn(audit.NS + "op_ahead_first", witness | prime)
        self.assertNotIn(audit.NS + "op_ahead_witness", exists | unique | prime)
        self.assertNotIn(audit.NS + "op_ahead_prime", exists | unique | witness)
        self.assertTrue(witness | prime <= proof("op_ahead_decide"))
        result = proof("op_ahead_landau")
        self.assertTrue(proof("op_ahead_decide") | exists | proof("op_square_odd") <= result)
        self.assertNotIn(audit.NS + "op_exact_landau", result)

    def test_delay_is_independent_of_prime_decision(self):
        def proof(name):
            return audit.lock.closure(self.data, audit.NS + name)

        upper, gap, far = proof("op_ahead_upper"), proof("op_ahead_gap"), proof("op_ahead_far")
        self.assertNotIn(audit.NS + "op_ahead_gap", upper | far)
        self.assertNotIn(audit.NS + "OPAheadNext", gap | far)
        self.assertTrue(proof("op_exact_transfer") <= far)
        delay = proof("op_ahead_delay")
        self.assertTrue(upper | gap | far | proof("op_ahead_next") <= delay)
        self.assertNotIn(audit.NS + "op_ahead_decide", delay)
        self.assertNotIn(audit.NS + "op_ahead_landau", delay)

    def test_every_supplier(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for result, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + result]
                scope.remove(audit.supplier_name(supplier))
                with self.subTest(result=result, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing proof path"):
                    audit.paths(scopes)
                scope.add(audit.supplier_name(supplier))

    def test_distinct_cutoffs(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for result, forbidden in (("op_avoid", "op_sieve"), ("op_sieve", "op_avoid"),
                                  ("op_line", "op_sieve"), ("op_scan", "op_perfect"),
                                  ("op_third", "op_other"), ("op_scaled", "op_excess"),
                                  ("op_window", "op_two_passes"),
                                  ("op_chain_product", "op_power_cancel"), ("op_force", "op_third"),
                                  ("op_short_window", "op_avoid"),
                                  ("op_multiple_gap", "op_short_window"), ("op_nested", "op_avoid"),
                                  ("op_product", "op_nested"), ("op_dichotomy", "op_pair"),
                                  ("op_even_source", "op_supplies"), ("op_supplies", "op_even_source"),
                                  ("op_shape", "op_shape_return"), ("op_shape_return", "op_shape"),
                                  ("op_special", "op_avoid"), ("op_exchange", "op_special"),
                                  ("op_single_root", "op_far"), ("op_far", "op_unbounded"),
                                  ("op_prime_limit", "op_large"), ("op_outside", "op_far"),
                                  ("op_earlier", "op_sieve"), ("op_history", "op_far"),
                                  ("op_previous_factors", "op_history"), ("op_perfect_history", "op_sieve"),
                                  ("op_donor", "op_donor_return"),
                                  ("op_donor_return", "op_donor"),
                                  ("op_power_hit", "op_even_hit"),
                                  ("op_incoming", "op_special"),
                                  ("op_exceptional", "op_turn_hit"),
                                  ("op_folded", "op_sieve"),
                                  ("op_avoid_all", "op_far"),
                                  ("op_first", "op_first_gcd"),
                                  ("op_first_gcd", "op_first"),
                                  ("op_first_far", "op_repeat_pattern"),
                                  ("op_repeat_pattern", "op_first_far"),
                                  ("op_full_hits", "op_first_far"),
                                  ("op_double_order", "op_turn_hit"),
                                  ("op_turn_hit", "op_both_classes"),
                                  ("op_both_removed", "op_special"),
                                  ("op_coprime_product", "op_special"),
                                  ("op_length_dvd", "op_five_hit"),
                                  ("op_length_cofactor", "op_five_source"),
                                  ("op_remove_group", "op_both_removed"),
                                  ("op_fourth_five", "op_thresholds"),
                                  ("op_three_passes", "op_special"),
                                  ("op_thresholds", "op_fourth_five"),
                                  ("op_four_primes", "op_remove_group"),
                                  ("op_next", "op_history"),
                                  ("op_history_window", "op_short_window"),
                                  ("op_prescribe", "op_first_far"),
                                  ("op_gap_product", "op_first"),
                                  ("op_triple_class", "op_special"),
                                  ("op_nine_or_fourth", "op_four_primes"),
                                  ("op_mirror_pair_gap", "op_five_class"),
                                  ("op_five_class", "op_special"),
                                  ("op_five_outside", "op_avoid_all"),
                                  ("op_five_gap", "op_five_outside"),
                                  ("op_partial", "op_first_far"),
                                  ("op_even_divisor_root", "op_single_root"),
                                  ("op_three_pieces", "op_history"),
                                  ("op_smaller_return", "op_even_root"),
                                  ("op_whole_cofactor", "op_partial"),
                                  ("op_three_returns", "op_whole_cofactor"),
                                  ("op_supply_pair", "op_special"),
                                  ("op_supply_triple", "op_fourth"),
                                  ("op_fourth", "op_four_primes"),
                                  ("op_ten_window", "op_history_window"),
                                  ("op_reduced", "op_completion"),
                                  ("op_completion", "op_exchange"),
                                  ("op_reduce_odd", "op_rebuild"),
                                  ("op_rebuild", "op_fourth"),
                                  ("op_odd_test", "op_half_column"),
                                  ("op_gap_exponent", "op_odd_test"),
                                  ("op_return_order", "op_square_length"),
                                  ("op_return_converse", "op_return_order"),
                                  ("op_square_cycle", "op_double_split"),
                                  ("op_double_special", "op_double_turn"),
                                  ("op_double_period", "op_double_split"),
                                  ("op_double_growth", "op_square_cycle"),
                                  ("op_double_scan", "op_pure_scan"),
                                  ("op_not_double_power", "op_not_equal_power"),
                                  ("op_multiplier_three", "op_three_powers"),
                                  ("op_three_powers", "op_power_square_limit"),
                                  ("op_period_three", "op_square_cycle"),
                                  ("op_third_repeat", "op_period_three"),
                                  ("op_donor_three_dvd", "op_three_split"),
                                  ("op_three_size", "op_donor_three_dvd"),
                                  ("op_three_scan", "op_double_scan"),
                                  ("op_not_three_power", "op_not_equal_power"),
                                  ("op_five_powers", "op_three_powers"),
                                  ("op_lift_complete", "op_lower_root"),
                                  ("op_lift_large", "op_lift_window"),
                                  ("op_lift_range", "op_lower_root"),
                                  ("op_lift_window", "op_lower_test"),
                                  ("op_window_far", "op_lower_miss"),
                                  ("op_lift_step", "op_lift_equal"),
                                  ("op_lift_index", "op_lift_window"),
                                  ("op_index_far", "op_lower_miss"),
                                  ("op_lift_exact", "op_lift_range"),
                                  ("op_lift_product", "op_lift_face"),
                                  ("op_lift_face_exists", "op_lift_product"),
                                  ("op_prime_return", "op_power_class"),
                                  ("op_period_prime_class", "op_five_scan"),
                                  ("op_five_length_cube", "op_period_prime_class"),
                                  ("op_prime_repeat", "op_third_repeat"),
                                  ("op_five_split", "op_three_split"),
                                  ("op_five_scan", "op_three_scan"),
                                  ("op_triple_limit", "op_five_powers"),
                                  ("op_cube_limit", "op_cube_norm"),
                                  ("op_cube_test", "op_cube_far"),
                                  ("op_cube_equal", "op_cube_limit"),
                                  ("op_cube_far", "op_window_far"),
                                  ("op_power_class", "op_cube_test"),
                                  ("op_cube_norm_far", "op_cube_test"),
                                  ("op_cube_obstruction", "op_cube_far"),
                                  ("op_prime_cube_hit", "op_prime_cube_orders"),
                                  ("op_prime_cube_orders", "op_prime_cube_hit"),
                                  ("op_prime_cube_far", "op_cube_obstruction"),
                                  ("op_step_exists", "op_step_ratios"),
                                  ("op_step_ratios", "op_step_exists"),
                                  ("op_row_diamond", "diamond_equal"),
                                  ("op_row_cube", "cube_readings"),
                                  ("op_diamond_scan", "op_prime_cube_far"),
                                  ("op_outer_sum", "op_row_cube"),
                                  ("op_cube_scan", "op_prime_cube_far"),
                                  ("op_scans_far", "op_name_repeat"),
                                  ("op_via_obstruction", "op_via_split"),
                                  ("op_via_split", "op_via_obstruction"),
                                  ("op_via_far", "op_scans_far"),
                                  ("op_donor_ratio", "op_donor_weight"),
                                  ("op_donor_weight", "op_donor_ratio"),
                                  ("op_donor_compare", "op_completion"),
                                  ("op_donor_limit", "op_triple_limit"),
                                  ("op_prime_cubic", "op_class_test"),
                                  ("op_class_pair", "op_cube_limit"),
                                  ("op_class_whole", "op_cube_limit"),
                                  ("op_class_test", "op_cube_test"),
                                  ("op_class_chain", "op_class_whole"),
                                  ("op_class_family", "op_avoid"),
                                  ("op_class_far", "op_cube_far"),
                                  ("op_class_multiple", "op_class_pair"),
                                  ("op_class_forced", "op_power_class"),
                                  ("op_class_conflict", "op_class_far"),
                                  ("op_relative", "op_first_image"),
                                  ("op_least_image", "CountCover"),
                                  ("op_image_far", "CountPrime"),
                                  ("op_image_far", "op_image_prescribe"),
                                  ("op_image_prescribe", "PrimeEquation"),
                                  ("op_image_prescribe", "op_least_image"),
                                  ("op_image_cost", "op_image_prescribe"),
                                  ("op_cycle_back", "op_cycle_cases"),
                                  ("op_cycle_cases", "op_cycle_back"),
                                  ("op_cycle_bound", "op_cycle_cases"),
                                  ("op_column_unique", "CountPrime"),
                                  ("op_gap_generation", "CountCover"),
                                  ("op_gap_column", "count_prime_factor"),
                                  ("op_gap_column", "op_sieve"),
                                  ("op_gap_unbounded", "op_gap_escape"),
                                  ("op_gap_excluded", "op_gap_choice"),
                                  ("op_gap_escape", "op_gap_unbounded"),
                                  ("op_gap_escape", "CountPrime"),
                                  ("op_gap_interval", "op_gap_escape"),
                                  ("op_gap_interval", "CountCover"),
                                  ("op_gap_transfer", "CountPrime"),
                                  ("op_gap_transfer", "op_image_far"),
                                  ("op_donor_length_free", "op_cycle_cases"),
                                  ("op_pure_period", "op_cycle_once"),
                                  ("op_cycle_once", "op_pure_period"),
                                  ("op_cube_donor", "op_cube_two"),
                                  ("op_weight_miss", "op_pure_period"),
                                  ("op_cycle_two", "op_cycle_exact"),
                                  ("op_cube_two", "op_prime_sevenths"),
                                  ("op_face_product", "op_face_realize"),
                                  ("op_face_realize", "op_face_class"),
                                  ("op_face_class", "op_face_realize"),
                                  ("op_face_only", "CountPrime"),
                                  ("op_face_only", "op_gap_column"),
                                  ("op_face_far", "op_face_unbounded"),
                                  ("op_face_unbounded", "op_face_far"),
                                  ("op_face_copies", "op_gap_transfer"),
                                  ("op_face_transfer", "op_gap_escape"),
                                  ("op_weight_scan", "OPCorrection"),
                                  ("op_weight_correction", "op_weight_scan"),
                                  ("op_cycle_weight", "op_cube_two"),
                                  ("op_cube_weight", "op_prime_narrow"),
                                  ("op_exact_length", "op_weight_scan"),
                                  ("op_exact_order", "op_weight_lengths"),
                                  ("op_weight_lengths", "op_cycle_weight"),
                                  ("op_square_excluded", "op_cycle_two"),
                                  ("op_exact_four", "op_prime_narrow"),
                                  ("op_cycle_floor", "op_prime_narrow"),
                                  ("op_prime_narrow", "op_prime_sevenths"),
                                  ("op_off_choice", "CountPrime"),
                                  ("op_off_back", "CountPrime"),
                                  ("op_off_single", "op_off_back"),
                                  ("op_band_all", "op_band_product"),
                                  ("op_band_prime", "op_band_forward"),
                                  ("op_band_value", "CountPrime"),
                                  ("op_band_back", "CountPrime"),
                                  ("op_band_forward", "op_band_back"),
                                  ("op_band_test", "op_band_value"),
                                  ("op_band_transfer", "op_band_unbounded"),
                                  ("op_band_unbounded", "op_band_transfer"),
                                  ("op_pure_length", "op_exact_length"),
                                  ("op_pure_order", "op_exact_order"),
                                  ("op_length_rest", "op_length_pair"),
                                  ("op_length_pair", "op_exact_base"),
                                  ("op_length_repeat", "op_cube_two"),
                                  ("op_idempotent_power", "op_cube_two"),
                                  ("op_idempotent_sum", "op_cube_two"),
                                  ("op_cycle_index", "op_cycle_once"),
                                  ("op_cycle_class", "op_cycle_index"),
                                  ("op_cycle_base", "op_cycle_index"),
                                  ("op_cube_index", "op_projector_split"),
                                  ("op_band_absorb", "op_band_high"),
                                  ("op_band_high", "op_band_absorb"),
                                  ("op_projector_exists", "CountPrime"),
                                  ("op_projector_live", "op_projector_exists"),
                                  ("op_projector_pieces", "op_projector_unit"),
                                  ("op_projector_nonzero", "op_projector_unit"),
                                  ("op_projector_split", "op_projector_unit"),
                                  ("op_projector_unit", "op_projector_nonzero"),
                                  ("op_projector_transfer", "op_projector_unit"),
                                  ("op_projector_small", "op_projector_unit"),
                                  ("op_projector_stable", "op_projector_nonzero"),
                                  ("op_projector_gap", "op_partial"),
                                  ("op_projector_window", "op_projector_end"),
                                  ("op_projector_end", "op_projector_window"),
                                  ("op_projector_unbounded", "op_band_unbounded"),
                                  ("op_projector_fifth", "op_projector_end"),
                                  ("op_repeated_size", "op_root_exhaust"),
                                  ("op_root_remainder", "op_root_finish"),
                                  ("op_root_exhaust", "op_root_band"),
                                  ("op_repeated_return", "op_orbit_match"),
                                  ("op_orbit_match", "op_root_exhaust"),
                                  ("op_orbit_equal", "op_word_match"),
                                  ("op_orbit_bound", "op_repeated_return"),
                                  ("op_orbit_donor", "op_cycle_two"),
                                  ("op_orbit_repeat", "op_cycle_two"),
                                  ("op_cycle_impossible", "op_cycle_cases"),
                                  ("op_no_cycle", "op_cycle_cases"),
                                  ("op_prime_strict", "op_prime_narrow"),
                                  ("op_batch_exists", "CountPrime"),
                                  ("op_batch_include", "op_batch_hit"),
                                  ("op_batch_hit", "op_batch_include"),
                                  ("op_batch_disjoint", "op_projector_high"),
                                  ("op_batch_once", "op_batch_extract"),
                                  ("op_batch_gcd", "op_batch_extract"),
                                  ("op_batch_extract", "op_batch_unit"),
                                  ("op_batch_unit", "op_batch_extract"),
                                  ("op_double_band_exists", "CountPrime"),
                                  ("op_double_band_hit", "op_double_band_keep"),
                                  ("op_double_band_keep", "op_double_band_hit"),
                                  ("op_double_band_unbounded", "op_projector_unbounded"),
                                  ("op_double_band_window", "op_double_band_hit"),
                                  ("op_double_band_separate", "op_double_band_hit"),
                                  ("op_column_return", "CountPrime"),
                                  ("op_column_exists", "CountPrime"),
                                  ("op_first_row_test", "op_large"),
                                  ("op_first_row_unique", "op_first_row_far"),
                                  ("op_first_row_whole", "CountPrime"),
                                  ("op_first_row_faces", "op_first_row_test"),
                                  ("op_first_row_far", "op_first_row_split"),
                                  ("op_first_row_split", "op_first_row_far"),
                                  ("op_first_row_return", "op_first_row_far"),
                                  ("op_raise_nine", "op_raise_cycle"),
                                  ("op_raise_length", "op_hept_return"),
                                  ("op_raise_miss", "op_raise_high"),
                                  ("op_raise_split", "op_hept_return"),
                                  ("op_raise_case", "op_raise_split"),
                                  ("op_raise_cycle", "op_raise_eleven"),
                                  ("op_raise_select", "op_raise_eleven"),
                                  ("op_raise_far", "op_cubic_uniform"),
                                  ("op_raise_uniform", "op_cubic_uniform"),
                                  ("op_close_sum", "op_close_factor"),
                                  ("op_close_factor", "op_close_sum"),
                                  ("op_close_step", "op_close_read"),
                                  ("op_close_cover", "op_close_step"),
                                  ("OPCloseAt", "op_close_read"),
                                  ("op_close_unique", "op_close_read"),
                                  ("op_close_block", "op_close_read"),
                                  ("op_close_four", "op_shift_origin"),
                                  ("op_close_path_bounds", "op_shift_path"),
                                  ("op_ahead_split", "op_ahead_first"),
                                  ("op_ahead_compare", "op_ahead_split"),
                                  ("op_ahead_reflect", "op_ahead_compare"),
                                  ("op_ahead_witness", "op_ahead_next"),
                                  ("OPAheadNext", "op_ahead_prime"),
                                  ("op_ahead_next", "op_ahead_witness"),
                                  ("op_ahead_unique", "op_ahead_next"),
                                  ("op_ahead_prime", "op_ahead_witness"),
                                  ("op_ahead_decide", "op_ahead_next"),
                                  ("op_ahead_landau", "op_exact_landau"),
                                  ("op_ahead_gap", "op_ahead_next"),
                                  ("op_ahead_upper", "op_ahead_gap"),
                                  ("op_ahead_far", "op_ahead_upper"),
                                  ("op_ahead_delay", "op_ahead_landau"),
                                  ("op_mixed_sign", "op_mixed_prime"),
                                  ("op_mixed_prime", "op_mixed_sign"),
                                  ("op_mixed_cut", "op_mixed_small"),
                                  ("op_mixed_small", "op_mixed_prime"),
                                  ("op_mixed_part", "op_mixed_sign"),
                                  ("op_mixed_weight", "op_orbit_far"),
                                  ("op_mixed_factor", "op_mixed_common"),
                                  ("op_mixed_power", "op_mixed_factor"),
                                  ("op_mixed_rows", "op_orbit_far"),
                                  ("op_mixed_far", "op_orbit_tail"),
                                  ("op_mixed_other", "op_mixed_far"),
                                  ("op_mixed_separation", "op_orbit_tail"),
                                  ("op_exact_adjust", "op_shift_lift"),
                                  ("op_exact_free", "op_exact_adjust"),
                                  ("op_exact_tests", "op_shift_lift"),
                                  ("op_exact_extend", "op_exact_adjust"),
                                  ("op_exact_transfer", "op_shift_origin"),
                                  ("op_exact_pair", "op_exact_split"),
                                  ("OPExactJoint", "op_exact_transfer"),
                                  ("op_exact_split", "op_exact_decide"),
                                  ("op_exact_landau", "op_shift_landau"),
                                  ("op_cubic_gap", "op_mixed_far"),
                                  ("op_cubic_product", "op_cubic_gap"),
                                  ("op_cubic_lower", "op_cubic_gap"),
                                  ("op_cubic_far", "op_mixed_separation"),
                                  ("op_cubic_uniform", "op_mixed_separation"),
                                  ("op_shift_fixed", "op_shift_charge"),
                                  ("op_shift_charge", "op_shift_fixed"),
                                  ("op_shift_cover", "op_shift_charge"),
                                  ("op_shift_prime", "op_shift_select"),
                                  ("op_shift_lift", "op_prescribe"),
                                  ("OPShiftPath", "op_shift_root"),
                                  ("op_shift_edge", "op_prescribe"),
                                  ("op_shift_unique", "op_shift_parent"),
                                  ("op_shift_root", "op_shift_parent"),
                                  ("op_shift_path", "op_shift_root"),
                                  ("op_shift_depth", "op_shift_path"),
                                  ("op_shift_origin", "op_shift_parent"),
                                  ("op_shift_landau", "op_shift_path"),
                                  ("op_orbit_sign", "op_orbit_ratio"),
                                  ("op_orbit_ratio", "op_orbit_sign"),
                                  ("op_orbit_unit_length", "op_orbit_sign"),
                                  ("op_orbit_length", "op_orbit_mark"),
                                  ("op_orbit_drop", "op_orbit_length"),
                                  ("op_orbit_uniform", "op_orbit_far"),
                                  ("op_orbit_tail", "op_shift_parent"),
                                  ("op_residue_tail", "op_residue_split"),
                                  ("op_residue_split", "op_residue_tail"),
                                  ("op_residue_parts", "op_focus_return"),
                                  ("op_residue_bound", "op_focus_return"),
                                  ("op_residue_exact", "op_focus_return"),
                                  ("op_orbit_limit", "op_repeated_scan"),
                                  ("op_orbit_short", "op_focus_return"),
                                  ("op_orbit_mark", "op_focus_return"),
                                  ("op_orbit_inject", "op_orbit_limit"),
                                  ("op_orbit_tag", "op_orbit_limit"),
                                  ("op_orbit_long", "op_residue_exact"),
                                  ("op_orbit_far", "op_first_family"),
                                  ("op_first_branch", "op_rough_window"),
                                  ("op_first_link", "op_first_branch"),
                                  ("op_first_family", "op_orbit_far"),
                                  ("op_scale_bound", "op_scale_linear"),
                                  ("op_scale_linear", "op_scale_bound"),
                                  ("op_scale_remainder", "op_scale_linear"),
                                  ("op_tail_slope", "op_tail_small"),
                                  ("op_tail_point", "op_tail_small"),
                                  ("op_isolate_step", "op_tail_small"),
                                  ("op_isolate_few", "op_isolate_once"),
                                  ("op_pure_tail", "op_isolate_few"),
                                  ("op_focus_read", "op_isolate_step"),
                                  ("op_focus_rows", "op_focus_donor"),
                                  ("op_focus_base", "op_isolate_step"),
                                  ("op_rough_scan", "op_rough_block"),
                                  ("op_rough_window", "op_solo_marks"),
                                  ("op_focus_growth", "op_focus_prime"),
                                  ("op_focus_prime", "op_focus_growth"),
                                  ("op_focus_unit", "op_focus_prime"),
                                  ("op_focus_rest", "op_focus_exact"),
                                  ("op_focus_return", "op_focus_cube"),
                                  ("op_cap_short", "op_share_limit"),
                                  ("op_cap_fold", "op_cap_return_pair"),
                                  ("op_cap_return_pair", "op_cap_fold"),
                                  ("op_cap_mixed", "op_share_limit"),
                                  ("op_cap_long", "op_share_limit"),
                                  ("OPCapAt", "op_share_limit"),
                                  ("op_cap_transfer", "op_cap_fixed"),
                                  ("op_cap_beyond", "op_log_window"),
                                  ("OPLogMark", "OPLogFamily"),
                                  ("op_log_scan", "op_log_supply"),
                                  ("op_log_supply", "op_log_scan"),
                                  ("op_log_window", "op_clean_window"),
                                  ("op_log_power", "op_solo_landau"),
                                  ("OPSoloRow", "OPNestRead"),
                                  ("op_solo_miss", "op_solo_local_pair"),
                                  ("op_solo_select", "op_solo_miss"),
                                  ("op_solo_marks", "op_log_window"),
                                  ("op_solo_gather", "op_log_window"),
                                  ("op_solo_forward", "op_solo_marks"),
                                  ("op_solo_back", "op_nest_prime"),
                                  ("op_solo_landau", "op_log_window"),
                                  ("op_share_pure", "op_completion"),
                                  ("op_share_perfect", "op_share_descent"),
                                  ("OPShareSource", "OPSharePart"),
                                  ("op_share_donor", "op_share_pure"),
                                  ("op_share_descent", "op_share_perfect"),
                                  ("op_share_limit", "op_clean_window"),
                                  ("OPClean", "OPNestHit"),
                                  ("op_clean_norm", "op_clean_decide"),
                                  ("op_clean_cost_two", "op_sift_cost_two"),
                                  ("op_clean_tail", "op_clean_decide"),
                                  ("op_clean_window", "OPSiftBudget"),
                                  ("op_clean_gather", "op_trio_gather"),
                                  ("op_clean_far", "op_unbounded"),
                                  ("op_five_supply_prime", "op_fifth_obstruction"),
                                  ("op_five_tally", "op_five_supply"),
                                  ("op_five_thirty_length", "op_five_eleven_read"),
                                  ("op_five_eleven_length", "op_five_thirty_read"),
                                  ("op_five_balance", "op_five_thirty_length"),
                                  ("op_five_sixth", "op_fifth_multiplier"),
                                  ("op_trio_small", "op_trio_power"),
                                  ("op_trio_power", "op_trio_small"),
                                  ("op_trio_lift", "op_trio_least"),
                                  ("op_trio_least", "op_trio_lift"),
                                  ("OPTrioExact", "OPContactFactor"),
                                  ("op_trio_roots", "op_trio_below"),
                                  ("OPTrioTest", "OPNestRead"),
                                  ("OPTrioWindow", "OPRowProduct"),
                                  ("op_trio_miss", "op_trio_roots"),
                                  ("op_trio_bound", "op_trio_lift"),
                                  ("op_trio_window", "op_trio_marks"),
                                  ("op_trio_marks", "op_trio_window"),
                                  ("op_trio_gather", "op_trio_forward"),
                                  ("op_trio_forward", "op_trio_back"),
                                  ("op_trio_back", "op_trio_forward"),
                                  ("op_trio_landau", "op_nest_landau"),
                                  ("op_fifth_plus_gap", "op_fifth_minus_gap"),
                                  ("op_fifth_minus_gap", "op_fifth_plus_gap"),
                                  ("op_fifth_length_general", "op_fifth_class"),
                                  ("OPFifthBlock", "CountPrime"),
                                  ("op_fifth_product", "op_fifth_plus_gap"),
                                  ("op_fifth_signs", "op_fifth_class"),
                                  ("op_fifth_turn", "op_fifth_product"),
                                  ("op_fifth_class", "op_fifth_signs"),
                                  ("op_fifth_read", "op_fifth_class"),
                                  ("op_fifth_obstruction", "op_fifth_length_general"),
                                  ("op_fifth_exclude", "op_class_multiplier"),
                                  ("op_fifth_limit", "op_class_limit"),
                                  ("OPForkRoot", "CountPrime"),
                                  ("OPForkDouble", "CountPrime"),
                                  ("op_fork_double", "op_fork_prime"),
                                  ("op_fork_prime", "op_fork_lift"),
                                  ("op_fork_lift", "op_fork_project"),
                                  ("op_fork_project", "op_fork_lift"),
                                  ("op_fork_count", "op_contact_minimum"),
                                  ("op_fork_even", "op_fork_count"),
                                  ("op_fork_mark", "op_fork_lift"),
                                  ("op_fork_history", "op_contact_minimum"),
                                  ("op_fork_contact", "op_contact_window"),
                                  ("op_fork_window", "op_contact_window"),
                                  ("op_class_seven_source", "op_class_seven_length"),
                                  ("op_class_seven_miss", "op_class_seven_source"),
                                  ("op_class_seven_length", "op_class_seven_miss"),
                                  ("op_class_seven_obstruction", "op_oct_multiplier"),
                                  ("op_class_eleven_back", "op_class_eleven_half"),
                                  ("op_class_eleven_half", "op_class_eleven_back"),
                                  ("op_class_eleven_miss", "op_class_seven_exclude"),
                                  ("op_class_twenty_three", "op_class_eleven_miss"),
                                  ("op_class_limit", "op_oct_limit"),
                                  ("OPDivisorContact", "OPContactMinimum"),
                                  ("OPDistanceContact", "OPDivisorContact"),
                                  ("op_contact_decide", "op_contact_minimum"),
                                  ("op_contact_distance_tests", "op_contact_decide"),
                                  ("op_contact_distances", "op_contact_minimum"),
                                  ("op_contact_minimum", "op_contact_decide"),
                                  ("op_contact_unique", "op_contact_push"),
                                  ("op_contact_strict", "op_contact_minimum"),
                                  ("op_contact_miss", "op_contact_minimum"),
                                  ("op_contact_window", "op_nest_landau"),
                                  ("op_oct_back", "op_oct_length"),
                                  ("op_oct_length_order", "op_oct_growth"),
                                  ("op_oct_triple_return", "op_oct_length_order"),
                                  ("op_oct_five", "op_oct_bound"),
                                  ("op_oct_miss", "op_quin_multiplier"),
                                  ("op_oct_nineteen", "op_oct_miss"),
                                  ("op_oct_sum", "op_quin_sum"),
                                  ("op_oct_limit", "op_quin_limit"),
                                  ("OPSpacingAt", "CountPrime"),
                                  ("OPSpacingPair", "CountGCD"),
                                  ("OPSpacingTriangle", "CountGCD"),
                                  ("op_spacing_gcd", "op_sift_after"),
                                  ("op_spacing_exists", "op_spacing_gcd"),
                                  ("op_spacing_read", "op_spacing_three_exists"),
                                  ("op_spacing_triangle_exists", "op_spacing_triple"),
                                  ("op_spacing_triangle_read", "op_spacing_gcd"),
                                  ("op_spacing_after", "op_sift_window"),
                                  ("op_quin_class_source", "op_quin_class_five"),
                                  ("op_quin_class_general", "op_quin_class_five"),
                                  ("op_quin_shared", "op_quin_gap"),
                                  ("op_quin_force", "op_quin_class_source"),
                                  ("op_quin_obstruction", "op_quin_class_five"),
                                  ("op_quin_exclude", "op_quin_multiplier"),
                                  ("op_quin_seventeen", "op_quin_exclude"),
                                  ("op_quin_multiplier", "op_quin_limit"),
                                  ("op_quin_sum", "op_fort_sum"),
                                  ("op_quin_limit", "op_fort_limit"),
                                  ("op_fort_split", "op_fort_length"),
                                  ("op_fort_length", "op_fort_split"),
                                  ("op_fort_bound", "op_sept_miss"),
                                  ("op_fort_miss", "op_deca_ten"),
                                  ("op_fort_multiplier", "op_fort_full"),
                                  ("op_fort_sum", "op_deca_limit"),
                                  ("op_fort_pair", "op_fort_limit"),
                                  ("op_fort_limit", "op_deca_limit"),
                                  ("op_sift_cost_two", "op_near_three"),
                                  ("op_sift_list_scale", "op_sift_filter"),
                                  ("op_sift_filter", "op_nest_supply"),
                                  ("op_sift_fan", "op_chorus_fan"),
                                  ("op_sift_block", "op_chorus_block"),
                                  ("op_sift_pack", "op_chorus_pack"),
                                  ("op_sift_window", "op_chorus_window"),
                                  ("op_sift_after", "op_sift_window"),
                                  ("op_deca_back", "op_deca_five"),
                                  ("op_deca_impossible", "op_deca_back"),
                                  ("op_deca_five", "op_deca_back"),
                                  ("op_deca_ten", "op_deca_limit_even"),
                                  ("op_deca_multiplier", "op_deca_full"),
                                  ("op_deca_limit", "op_nona_limit"),
                                  ("op_chorus_fan", "op_crowd_fan"),
                                  ("op_chorus_block", "op_nest_fan"),
                                  ("op_chorus_joint", "op_chorus_window"),
                                  ("op_chorus_pack", "op_chorus_block"),
                                  ("op_chorus_window", "op_nest_landau"),
                                  ("op_chorus_common", "op_chorus_window"),
                                  ("op_chorus_compare", "op_chorus_together"),
                                  ("op_chorus_motion", "op_chorus_common"),
                                  ("op_chorus_return", "op_chorus_motion"),
                                  ("op_span_order", "op_prime_multiplier"),
                                  ("op_span_root", "op_span_growth"),
                                  ("op_span_cost", "op_span_other"),
                                  ("op_span_donor", "op_span_order"),
                                  ("op_span_miss", "op_nona_limit"),
                                  ("op_span_not_prime", "op_nona_limit"),
                                  ("op_span_composite", "op_nona_limit"),
                                  ("op_space_pair", "op_nest_index"),
                                  ("op_space_strip", "op_space_pair"),
                                  ("op_space_pick", "op_nest_sharp"),
                                  ("op_space_choose", "op_space_width"),
                                  ("op_space_width", "op_nest_fan"),
                                  ("op_space_window", "op_nest_almost"),
                                  ("op_nona_length_cube", "op_nona_growth"),
                                  ("op_nona_pair", "op_nona_growth"),
                                  ("op_nona_upper", "op_nona_lower"),
                                  ("op_nona_lower", "op_nona_upper"),
                                  ("op_nona_scan", "op_sept_nine"),
                                  ("op_nona_multiplier", "op_sept_limit"),
                                  ("op_nona_limit", "op_sept_limit"),
                                  ("op_prime_scale", "op_nona_limit"),
                                  ("op_nest_threshold", "CountPrime"),
                                  ("op_nest_unit", "op_nest_prime"),
                                  ("op_nest_sharp", "op_nest_prime"),
                                  ("op_nest_almost", "op_nest_landau"),
                                  ("op_nest_fan", "op_nest_thin"),
                                  ("op_nest_thin", "op_nest_fan"),
                                  ("op_nest_block", "op_nest_landau"),
                                  ("op_nest_motion", "op_nest_landau"),
                                  ("op_nest_landau", "op_nest_almost"),
                                  ("op_prime_scale_order", "op_prime_scale_growth"),
                                  ("op_prime_scale_growth", "op_prime_scale_order"),
                                  ("op_prime_scale_short", "op_prime_scale_order"),
                                  ("op_prime_scale_exact", "op_sept_nine"),
                                  ("op_sept_length", "op_sept_gap"),
                                  ("op_sept_gap_limit", "op_sept_growth"),
                                  ("op_sept_growth", "op_sept_gap"),
                                  ("op_sept_bound", "op_sept_gap"),
                                  ("op_sept_scan", "op_stair_multiplier"),
                                  ("op_sept_nine", "op_stair_limit"),
                                  ("op_sept_limit", "op_stair_limit"),
                                  ("op_hex_return", "op_hex_half"),
                                  ("op_hex_split", "op_stair_square"),
                                  ("op_stair_square", "op_hex_split"),
                                  ("op_stair_residual", "op_hex_return"),
                                  ("op_stair_multiplier", "op_quad_cube"),
                                  ("op_stair_limit", "op_quad_cube"),
                                  ("op_many_cover", "op_many_fresh"),
                                  ("op_many_supply", "op_many_equal"),
                                  ("op_crowd", "op_many_supply"),
                                  ("op_many_equal", "op_near_three"),
                                  ("op_many_joint", "op_many_equal"),
                                  ("op_many_motion", "op_many_cross"),
                                  ("op_near_three", "op_many_supply"),
                                  ("op_many_fan", "op_near_three"),
                                  ("op_many_cross", "op_many_motion"),
                                  ("op_tri_split", "op_tri_rest"),
                                  ("op_tri_rest", "op_tri_split"),
                                  ("op_tri_pair", "op_tri_rest"),
                                  ("op_tri_cycle", "op_quad_eleven"),
                                  ("op_quad_nonunit", "op_tri_cycle"),
                                  ("op_quad_unit", "op_quad_nonunit"),
                                  ("op_quad_cube", "op_nine_cube"),
                                  ("op_lock_exists", "op_lift_batch_step"),
                                  ("op_lock_line_test", "op_lock_exists"),
                                  ("op_lift_batch_step", "op_lock_line_test"),
                                  ("op_lift_batch_all", "op_grid_motion"),
                                  ("op_lift_batch_landau", "op_grid_motion"),
                                  ("op_lift_batch_motion", "op_lift_batch_landau"),
                                  ("op_hept_cycle", "op_nine_gap"),
                                  ("op_hept_min", "op_nine_gap"),
                                  ("op_nine_cube", "op_seven_cube"),
                                  ("op_cell_test", "op_inside_full"),
                                  ("op_inside_miss", "op_grid_total"),
                                  ("op_inside_full", "op_inside_miss"),
                                  ("op_cell_bulk", "op_inside_full"),
                                  ("op_inside_part", "op_inside_miss"),
                                  ("op_inside_quotient", "op_grid_motion"),
                                  ("op_inside_batch", "op_inside_quotient"),
                                  ("op_inside_landau", "op_unbounded"),
                                  ("op_inside_small", "op_inside_own"),
                                  ("op_inside_own", "op_inside_small"),
                                  ("op_inside_motion", "op_inside_landau"),
                                  ("op_seven_cube", "op_grid_prime"),
                                  ("op_grid_fact", "op_grid_visible"),
                                  ("op_grid_exists", "op_grid_face"),
                                  ("op_grid_transfer", "op_grid_exists"),
                                  ("op_grid_total", "op_grid_level"),
                                  ("op_grid_common", "op_grid_exists"),
                                  ("op_grid_visible", "op_grid_split"),
                                  ("op_grid_mass", "op_silent_far"),
                                  ("op_grid_uniform", "op_silent_far"),
                                  ("op_grid_prime", "op_wide_prime"),
                                  ("op_grid_motion", "op_wide_motion"),
                                  ("op_quint_min", "op_six_cube"),
                                  ("op_quint_cycle", "op_six_strict"),
                                  ("op_short_cover", "op_silent_far"),
                                  ("op_cover_cube", "op_short_cover"),
                                  ("op_cover_select", "op_stride_peak"),
                                  ("op_stride_peak", "op_silent_far"),
                                  ("op_wide_prime", "op_first_ratio"),
                                  ("op_wide_input", "op_first_ratio"),
                                  ("op_column_measures", "op_first_row_whole"),
                                  ("op_wide_sides", "op_first_row_test"),
                                  ("op_wide_displace", "op_wide_input"),
                                  ("op_wide_prior", "op_wide_input"),
                                  ("op_wide_agreement", "op_first_row_test"),
                                  ("op_wide_motion", "op_dual_landau"),
                                  ("op_five_exception", "op_mixed_cycle"),
                                  ("op_six_split", "op_mixed_five"),
                                  ("op_six_strict", "op_mixed_strict"),
                                  ("op_six_cube", "op_mixed_cube"),
                                  ("op_dual_read", "CountPrime"),
                                  ("op_dual_test", "CountPrime"),
                                  ("op_dual_strict", "op_dual_landau"),
                                  ("op_dual_landau", "op_dual_strict"),
                                  ("op_first_diamond", "op_dual_test"),
                                  ("op_silent_block", "op_peak_product"),
                                  ("op_silent_step", "op_peak_product"),
                                  ("op_silent_far", "op_scan_miss"),
                                  ("op_silent_miss", "op_silent_step"),
                                  ("op_silent_peak", "op_silent_far"),
                                  ("op_mixed_split", "op_carry_cycle"),
                                  ("op_repeat_mixed", "op_mixed_split"),
                                  ("op_third_carry", "op_repeat_mixed"),
                                  ("op_mixed_block", "op_weight_miss"),
                                  ("op_mixed_finish", "op_mixed_block"),
                                  ("op_mixed_cycle", "op_carry_cycle"),
                                  ("op_mixed_five", "op_mixed_cycle"),
                                  ("op_mixed_strict", "op_prime_strict"),
                                  ("op_mixed_cube", "op_prime_below"),
                                  ("op_delete_limit", "op_cover_short"),
                                  ("op_cover_short", "op_scan_short"),
                                  ("op_cover_fresh", "op_scan_fresh"),
                                  ("op_cover_endpoint", "op_scan_root"),
                                  ("op_cover_first", "op_first_ratio"),
                                  ("op_cover_rows", "op_center_ratio"),
                                  ("op_cover_inputs", "CountPrime"),
                                  ("op_cover_motions", "op_cover_rows"),
                                  ("op_fact_dvd", "op_peak_distance"),
                                  ("op_batch_lower", "op_fact_dvd"),
                                  ("op_batch_peak", "op_batch_lower"),
                                  ("op_peak_distance", "op_peak_rule"),
                                  ("op_peak_product", "op_batch_lower"),
                                  ("op_part_miss", "op_peak_product"),
                                  ("op_scan_parameters", "op_peak_product"),
                                  ("op_scan_short", "op_peak_product"),
                                  ("op_scan_fresh", "op_scan_root"),
                                  ("op_scan_root", "op_scan_fresh"),
                                  ("op_scan_ratio", "op_scan_fresh"),
                                  ("op_first_ratio", "op_first_row_far"),
                                  ("op_center_ratio", "op_center_split"),
                                  ("op_orbit_carry", "op_orbit_match"),
                                  ("op_carry_match", "op_orbit_match"),
                                  ("op_carry_offset", "op_quarter_lift"),
                                  ("op_carry_bound", "op_orbit_bound"),
                                  ("op_carry_donor", "op_orbit_donor"),
                                  ("op_carry_parity", "op_carry_donor"),
                                  ("op_carry_cycle", "op_cycle_two"),
                                  ("op_donor_unequal", "op_no_cycle"),
                                  ("op_donor_difference", "op_no_cycle"),
                                  ("op_donor_triple", "op_cycle_impossible"),
                                  ("op_donor_double", "op_prime_strict"),
                                  ("op_single_cube", "op_prime_strict"),
                                  ("op_prime_below", "op_prime_strict"),
                                  ("op_gap_common", "op_first_row_test"),
                                  ("op_shared_image", "op_first_row_test"),
                                  ("op_return_center", "op_first_row_test"),
                                  ("op_center_only", "op_first_row_test"),
                                  ("op_first_center", "op_center_only"),
                                  ("op_first_shared", "op_center_only"),
                                  ("op_center_agreement", "op_first_row_test"),
                                  ("op_center_split", "op_center_agreement"),
                                  ("op_center_landau", "op_first_row_return"),
                                  ("op_off_exact", "CountPrime"),
                                  ("op_off_read", "CountPrime"),
                                  ("op_off_transfer", "CountPrime"),
                                  ("op_off_quadratic", "CountPrime"),
                                  ("op_name_views_down", "op_name_views_up"),
                                  ("op_name_entries", "op_name_local"),
                                  ("op_name_local", "op_name_entries"),
                                  ("op_name_repeat", "op_laws"),
                                  ("op_laws", "op_name_repeat"),
                                  ("op_square_length", "op_power_growth"),
                                  ("op_pure_scan", "op_fourth"),
                                  ("op_power_limit", "op_power_history"),
                                  ("op_power_history", "op_perfect_history"),
                                  ("op_third_sieve", "op_half_column"),
                                  ("op_lower_root", "op_lift_equal"),
                                  ("op_lift_equal", "op_lower_root"),
                                  ("op_lower_test", "op_loose_root"),
                                  ("op_lower_far", "op_lower_miss"),
                                  ("op_lower_miss", "op_lower_far"),
                                  ("op_loose_count", "op_lower_root"),
                                  ("op_gap_sieve", "op_gap_run"),
                                  ("op_half_column", "op_short_window"),
                                  ("op_gap_far", "op_avoid"),
                                  ("op_gap_counter", "op_gap_sieve")):
            scope = scopes[audit.NS + result]
            scope.add(audit.NS + forbidden)
            with self.assertRaisesRegex(ValueError, "Dependent comparison"):
                audit.paths(scopes)
            scope.remove(audit.NS + forbidden)

    def test_closed_witness(self):
        self.assertTrue({audit.ENTRY, audit.FIELD, audit.NS + "polar_recover"} <=
                        set(self.data[audit.MODEL][3]))

    def test_changed_return_equation(self):
        row = self.data[audit.ENTRY]
        self.assertIn("Q k t ↔", row[2])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        self.rejected("Changed input")

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["extra", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_changed_support(self):
        self.data[audit.NS + "SameViews"][3].append("And")
        self.rejected("Changed selection dependency")

    def test_model_is_closed(self):
        self.args[audit.MODEL].append(["given", True, "Exists", ["Exists"]])
        self.rejected("Model must be closed")

    def test_missing_theorem(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_new_type_dependency(self):
        self.data[audit.ENTRY][4].append("NewHost.hidden")
        self.rejected("Untraced dependency")

    def test_new_dependency_in_helper(self):
        self.data[audit.NS + "count_common_multiple"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_prime_supplier(self):
        self.data[audit.NS + "op_sieve"][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
