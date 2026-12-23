import Vars1.Exec
import Vars1.ExecPass3
import Vars1.ExecFrame
import Vars1.ExecCut
import Vars1.ExecPivot
import Vars1.ExecLag

/-! `vars1exec`: one line of facts in, one line of status words out (`Vars1.Exec`, `Vars1.ExecPass3`, `Vars1.ExecFrame`, `Vars1.ExecCut`, `Vars1.ExecPivot`, `Vars1.ExecLag`).

* Base mode (`N ...`): outputs Passes 1–2 `statusByte` (`0..127`) per cell (`Vars1.Exec.statuses`).
* Pass 3 mode (`P3 N P S scopeTip R ...`): outputs Passes 1–2 `statusByte` + bits `128` (`Settled`), `256`
  (`Provisional`), `512` (`Grounded`) per cell (`Vars1.Exec.statuses3`).
* Frame mode (`FR n kCnt rules waiting rulesWaiting [cells] grounded target`): outputs `covered` followed by
  8 count-prefixed sorted index lists (`read`, `guard`, `judges`, `named`, `sources`, `evaluated`, `watch`, `fallback`).
* Delta mode (`DL n kCnt rules waiting rulesWaiting [cells] grounded [delta]`): outputs count-prefixed sorted
  list of dirty evaluated cell indices (`Vars1.Exec.execDirty`).
* Cut/Gain mode (`CT <P3 body> target admPol accPol [roster] [n × (ownerPol, [initEnd])]`): outputs
  `<grd 0|1> <lose.length> [<co.length> <k...>] <gain.length> [<co.length> <k...>]` (`Vars1.Exec.execPowerGrounded`).
* Pivot mode (`PV <P3 body> <actCount> [<kind> <key> <target> <vid>]...`): outputs
  `<actCount> [<refused 0|1> <flips.length> [<v> <s0> <s1> <g0> <g1>]...]` (`Vars1.Exec.execPivotBatch`).
* Lag mode (`LG <P3 here> <P3 there> <nUids> [<uidInHere>...] [<hereThereOrigin>...] [<hereOwnerPol>...] [<hereUid>...] [<thereUid>...] <sharedCount> [<hIdx> <tIdx>]...`): outputs
  `<rowCount> [<hIdx> <standsH> <standsT> <followCode> <lenB> [<uid> <kind> <srcHere>...] <lenA> [<uid> <kind> <srcHere>...] <lenPins> [<accIdx>...] <lenRests> [<uIdx>...]]...` (`Vars1.Exec.execLag`). -/

open Vars1
open Vars1.Exec

abbrev Parser := StateT (List Nat) Option

def pNat : Parser Nat := fun xs =>
  match xs with
  | x :: rest => some (x, rest)
  | [] => none

def pBool : Parser Bool := do
  return (← pNat) != 0

def pOpt : Parser (Option Nat) := do
  let x ← pNat
  return if x = 0 then none else some (x - 1)

def pListOf {α : Type} (p : Parser α) : Parser (List α) := do
  let n ← pNat
  let rec go : Nat → List α → Parser (List α)
    | 0, acc => pure acc.reverse
    | k + 1, acc => do go k ((← p) :: acc)
  go n []

def pEdge : Parser Edge := do
  let dst ← pNat
  let auth ← pBool
  return { dst, auth }

def pCellBase : Parser CellF := do
  let isLocal ← pBool
  let isAcc ← pBool
  let isVerdict ← pBool
  let verdictInvalid ← pBool
  let origin ← pNat
  let authorized ← pBool
  let payload ← pOpt
  let relies ← pListOf pNat
  let refs ← pListOf pNat
  let sup ← pListOf pEdge
  let ret ← pListOf pEdge
  let inv ← pListOf pEdge
  return ⟨isLocal, isAcc, isVerdict, verdictInvalid, origin, authorized, payload, relies, refs, sup, ret, inv⟩

def schemaOfCode : Nat → Option Vars1.Schema
  | 0 => some .scope
  | 1 => some .acceptance
  | 2 => some .contract
  | 3 => some .decision
  | 4 => some .question
  | 5 => some .verdict
  | 6 => some .metaSchema
  | 7 => some .checkpoint
  | 8 => some .cycleWitness
  | 9 => some .computation
  | 10 => some .axiom
  | 11 => some .other
  | 12 => some .projection
  | n + 13 => some (.other (n + 1))

def pSchema : Parser Vars1.Schema := do
  match schemaOfCode (← pNat) with
  | some s => pure s
  | none => fun _ => none

def pCell3 : Parser CellP3 := do
  let schema ← pSchema
  let customPol ← pOpt
  let pol0 ← pNat
  let accScope ← pOpt
  let req ← pBool
  let expectedSchema ← pSchema
  let attested ← pBool
  let replayed ← pBool
  let witness ← pOpt
  let verifier ← pNat
  let attests ← pListOf pNat
  return { schema, attests, customPol, pol0, accScope, req, expectedSchema, attested, replayed, witness, verifier }

def pPol : Parser PolF := do
  let thr ← pNat
  let keys ← pListOf pNat
  return { thr, keys }

def pSeal : Parser SealF := do
  let target ← pNat
  let ctx ← pNat
  let key ← pNat
  return { target, ctx, key }

def pPair : Parser (Nat × Nat) := do
  return (← pNat, ← pNat)

def pCount (k : Nat) {α : Type} (p : Parser α) : Parser (Array α) := do
  let rec go : Nat → Array α → Parser (Array α)
    | 0, acc => pure acc
    | m + 1, acc => do go m (acc.push (← p))
  go k #[]

def parseBase (ts : List Nat) : Option (Array CellF) :=
  match ts with
  | n :: rest => do
      let (cells, rem) ← (pCount n pCellBase).run rest
      if rem.isEmpty then pure cells else none
  | [] => none

def pFacts3 : Parser Facts3 := do
  let n ← pNat
  let pCnt ← pNat
  let sCnt ← pNat
  let scopeTip ← pNat
  let rCnt ← pNat
  let pols ← pCount pCnt pPol
  let both ← pCount n (do
    let b ← pCellBase
    let c ← pCell3
    return (b, c))
  let sealsArr ← pCount sCnt pSeal
  let replayArr ← pCount rCnt pPair
  let baseArr := both.map Prod.fst
  let c3Arr := both.map Prod.snd
  let base : Facts := { n, cell := fun w => baseArr.getD w default }
  return {
    base
    cell3 := fun w => c3Arr.getD w default
    pols
    seals := sealsArr.toList
    scopeTip
    replayOK := replayArr.toList
  }

def parseP3 (ts : List Nat) : Option Facts3 := do
  let (F3, rem) ← pFacts3.run ts
  if !rem.isEmpty then none else pure F3

def pCutMeta (n : Nat) : Parser CutMeta := do
  let target ← pNat
  let admPol ← pNat
  let accPol ← pNat
  let roster ← pListOf pNat
  let metaArr ← pCount n (do
    let ownerPol ← pBool
    let initEnd ← pListOf pNat
    return (ownerPol, initEnd))
  return {
    target
    admPol
    accPol
    roster
    ownerPol := fun w => (metaArr.getD w (false, [])).1
    initEnd := fun w => (metaArr.getD w (false, [])).2
  }

def parseCT (ts : List Nat) : Option (Facts3 × CutMeta) := do
  let ((F3, M), rem) ← (do
    let F3 ← pFacts3
    let M ← pCutMeta F3.base.n
    return (F3, M)).run ts
  if !rem.isEmpty then none else pure (F3, M)

def pPivotAct : Parser PivotAct := do
  let kind ← pNat
  let key ← pNat
  let target ← pNat
  let vid ← pNat
  return match kind with
    | 0 => .attest key target
    | 1 => .withdraw key target vid
    | 2 => .witness key target
    | 3 => .cosign key target
    | _ => .other key target

def parsePV (ts : List Nat) : Option (Facts3 × List PivotAct) := do
  let ((F3, acts), rem) ← (do
    let F3 ← pFacts3
    let acts ← pListOf pPivotAct
    return (F3, acts)).run ts
  if !rem.isEmpty then none else pure (F3, acts)

def pLagFacts : Parser LagFacts := do
  let here ← pFacts3
  let there ← pFacts3
  let nUids ← pNat
  let uidInHere ← pCount nUids pBool
  let hereThereOrigin ← pCount here.base.n pBool
  let hereOwnerPol ← pCount here.base.n pBool
  let hereUid ← pCount here.base.n pNat
  let thereUid ← pCount there.base.n pNat
  let shared ← pListOf pPair
  return { here, there, hereThereOrigin, hereOwnerPol, hereUid, thereUid, uidInHere, shared }

def parseLG (ts : List Nat) : Option LagFacts := do
  let (L, rem) ← pLagFacts.run ts
  if !rem.isEmpty then none else pure L

def pFrameCell : Parser FrameCell := do
  let isLocal ← pBool
  let isEval ← pBool
  let isVerdict ← pBool
  let isLatching ← pBool
  let hasOwnPol ← pBool
  let attests ← pListOf pNat
  let payload ← pOpt
  let namedKey ← pOpt
  let namedCell ← pOpt
  let relies ← pListOf pNat
  let evict ← pListOf pNat
  let supersedes ← pListOf pNat
  return {
    isLocal, isEval, isVerdict, isLatching, hasOwnPol,
    attests, payload, namedKey, namedCell, relies, evict, supersedes
  }

def pFrameFacts : Parser FrameFacts := do
  let n ← pNat
  let kCnt ← pNat
  let rules ← pNat
  let waiting ← pBool
  let rulesWaiting ← pBool
  let cells ← pCount n pFrameCell
  return { n, kCnt, cell := fun w => cells.getD w default, rules, waiting, rulesWaiting }

def pDeltaFacts : Parser DeltaFacts := do
  let newScopeRulesChange ← pBool
  let newScopeFallback ← pBool
  let newEvicts ← pListOf pNat
  let newAttests ← pListOf pNat
  let newVerdictPayloads ← pListOf pNat
  let newVerdictNamedCells ← pListOf pNat
  let newSeals ← pListOf pNat
  return {
    newScopeRulesChange, newScopeFallback, newEvicts, newAttests,
    newVerdictPayloads, newVerdictNamedCells, newSeals
  }

def parseFR (ts : List Nat) : Option (FrameFacts × Bool × Nat) := do
  let ((F, grounded, target), rem) ← (do
    let F ← pFrameFacts
    let grounded ← pBool
    let target ← pNat
    return (F, grounded, target)).run ts
  if !rem.isEmpty then none else pure (F, grounded, target)

def parseDL (ts : List Nat) : Option (FrameFacts × Bool × DeltaFacts) := do
  let ((F, grounded, D), rem) ← (do
    let F ← pFrameFacts
    let grounded ← pBool
    let D ← pDeltaFacts
    return (F, grounded, D)).run ts
  if !rem.isEmpty then none else pure (F, grounded, D)

def fmtNatList (xs : List Nat) : String :=
  " ".intercalate ((xs.length :: xs).map toString)

def fmtCoalitions (cs : List (List Nat)) : String :=
  " ".intercalate (toString cs.length :: cs.map fmtNatList)

def fmtBool (b : Bool) : String :=
  if b then "1" else "0"

def fmtPivotRes (res : List (Bool × List (Nat × Bool × Bool × Bool × Bool))) : String :=
  let entryStr : (Bool × List (Nat × Bool × Bool × Bool × Bool)) → String
    | (refused, flips) =>
        let flipStrs := flips.map fun (v, s0, s1, g0, g1) =>
          " ".intercalate [toString v, fmtBool s0, fmtBool s1, fmtBool g0, fmtBool g1]
        " ".intercalate (fmtBool refused :: toString flips.length :: flipStrs)
  " ".intercalate (toString res.length :: res.map entryStr)

def fmtLagEdges (es : List (Nat × Nat × Bool)) : String :=
  let items := es.map fun (u, k, s) => " ".intercalate [toString u, toString k, fmtBool s]
  " ".intercalate (toString es.length :: items)

def fmtLagRows (rows : List LagRow) : String :=
  let rowStr (r : LagRow) : String :=
    let fcode := match r.follow with | some f => f.toCode | none => 0
    " ".intercalate [
      toString r.hIdx,
      fmtBool r.standsHere,
      fmtBool r.standsThere,
      toString fcode,
      fmtLagEdges r.edgesThereOnly,
      fmtLagEdges r.edgesHereOnly,
      fmtNatList r.pinnedBy,
      fmtNatList r.restsHere
    ]
  " ".intercalate (toString rows.length :: rows.map rowStr)

def evalLine (line : String) : String :=
  let raw := (line.splitOn " ").filter (· ≠ "")
  match raw with
  | "P3" :: rest =>
      let ts := rest.map String.toNat!
      match parseP3 ts with
      | some F3 => " ".intercalate ((statuses3 F3).map toString)
      | none => "E"
  | "CT" :: rest =>
      let ts := rest.map String.toNat!
      match parseCT ts with
      | some (F3, M) =>
          let (grd, lose, gain) := execPowerGrounded F3 M
          " ".intercalate [if grd then "1" else "0", fmtCoalitions lose, fmtCoalitions gain]
      | none => "E"
  | "PV" :: rest =>
      let ts := rest.map String.toNat!
      match parsePV ts with
      | some (F3, acts) => fmtPivotRes (execPivotBatch F3 acts)
      | none => "E"
  | "LG" :: rest =>
      let ts := rest.map String.toNat!
      match parseLG ts with
      | some L => fmtLagRows (execLag L)
      | none => "E"
  | "FR" :: rest =>
      let ts := rest.map String.toNat!
      match parseFR ts with
      | some (F, grounded, target) =>
          let r := execFrame F target grounded
          " ".intercalate [
            if r.covered then "1" else "0",
            fmtNatList (boolArrToList r.read),
            fmtNatList (boolArrToList r.guard),
            fmtNatList (boolArrToList r.judges),
            fmtNatList (boolArrToList r.named),
            fmtNatList (boolArrToList r.sources),
            fmtNatList (boolArrToList r.evaluated),
            fmtNatList (boolArrToList r.watch),
            fmtNatList (boolArrToList r.fallback)
          ]
      | none => "E"
  | "DL" :: rest =>
      let ts := rest.map String.toNat!
      match parseDL ts with
      | some (F, grounded, D) =>
          fmtNatList (boolArrToList (execDirty F grounded D))
      | none => "E"
  | _ =>
      let ts := raw.map String.toNat!
      match parseBase ts with
      | some cells =>
          let F : Facts := { n := cells.size, cell := fun w => cells.getD w default }
          " ".intercalate ((statuses F).map toString)
      | none => "E"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (evalLine line.trim)
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
