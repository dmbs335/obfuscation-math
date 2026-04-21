namespace ObfuscationMath.Core.KAT

inductive KatExpr (test atom : Type) where
  | zero : KatExpr test atom
  | one : KatExpr test atom
  | test : test -> KatExpr test atom
  | atom : atom -> KatExpr test atom
  | plus : KatExpr test atom -> KatExpr test atom -> KatExpr test atom
  | seq : KatExpr test atom -> KatExpr test atom -> KatExpr test atom
  | star : KatExpr test atom -> KatExpr test atom
deriving Repr

structure KatModel (state test atom : Type) where
  testSem : test -> state -> Prop
  atomSem : atom -> state -> state -> Prop

inductive KatHolds {state test atom : Type} (m : KatModel state test atom) :
    KatExpr test atom -> state -> state -> Prop where
  | one {s : state} :
      KatHolds m (.one : KatExpr test atom) s s
  | test {t : test} {s : state} :
      m.testSem t s -> KatHolds m (.test t : KatExpr test atom) s s
  | atom {a : atom} {src dst : state} :
      m.atomSem a src dst -> KatHolds m (.atom a : KatExpr test atom) src dst
  | plus_left {r s : KatExpr test atom} {src dst : state} :
      KatHolds m r src dst -> KatHolds m (.plus r s) src dst
  | plus_right {r s : KatExpr test atom} {src dst : state} :
      KatHolds m s src dst -> KatHolds m (.plus r s) src dst
  | seq {r s : KatExpr test atom} {src mid dst : state} :
      KatHolds m r src mid ->
      KatHolds m s mid dst ->
      KatHolds m (.seq r s) src dst
  | star_refl {r : KatExpr test atom} {s : state} :
      KatHolds m (.star r) s s
  | star_step {r : KatExpr test atom} {src mid dst : state} :
      KatHolds m r src mid ->
      KatHolds m (.star r) mid dst ->
      KatHolds m (.star r) src dst

def guardedAtom {test atom : Type} (srcTest : test) (a : atom) (dstTest : test) :
    KatExpr test atom :=
  .seq (.test srcTest) (.seq (.atom a) (.test dstTest))

theorem katHolds_of_pointwise
    {state test atom : Type}
    {m1 m2 : KatModel state test atom}
    (htest : forall t s, m1.testSem t s -> m2.testSem t s)
    (hatom : forall a src dst, m1.atomSem a src dst -> m2.atomSem a src dst)
    {expr : KatExpr test atom}
    {src dst : state} :
    KatHolds m1 expr src dst ->
      KatHolds m2 expr src dst := by
  intro h
  induction h with
  | one =>
      exact KatHolds.one
  | test hp =>
      exact KatHolds.test (htest _ _ hp)
  | atom hp =>
      exact KatHolds.atom (hatom _ _ _ hp)
  | plus_left _ ih =>
      exact KatHolds.plus_left ih
  | plus_right _ ih =>
      exact KatHolds.plus_right ih
  | seq _ _ ihr ihs =>
      exact KatHolds.seq ihr ihs
  | star_refl =>
      exact KatHolds.star_refl
  | star_step _ _ ihr ihstar =>
      exact KatHolds.star_step ihr ihstar

theorem katHolds_congr
    {state test atom : Type}
    {m1 m2 : KatModel state test atom}
    (htest : forall t s, m1.testSem t s <-> m2.testSem t s)
    (hatom : forall a src dst, m1.atomSem a src dst <-> m2.atomSem a src dst)
    {expr : KatExpr test atom}
    {src dst : state} :
    KatHolds m1 expr src dst <-> KatHolds m2 expr src dst := by
  constructor
  · exact katHolds_of_pointwise
      (fun t s => (htest t s).mp)
      (fun a src dst => (hatom a src dst).mp)
  · exact katHolds_of_pointwise
      (fun t s => (htest t s).mpr)
      (fun a src dst => (hatom a src dst).mpr)

end ObfuscationMath.Core.KAT
