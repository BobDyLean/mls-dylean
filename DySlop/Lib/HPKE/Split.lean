/-
  Port of `DY.Lib.HPKE.Split`: split HPKE predicates.

  As in DY*, local HPKE predicates have the type of the global one (`HpkePred`, DY*'s `hpke_crypto_predicate`),
  and the tag of an HPKE usage `(tag, data)` is `tag`.
  Local HPKE predicates for the usage tags `tags` are `HpkePred.Local tags`, e.g.
    `def myPred: HpkePred.Local ["MyTag"] := .single { Pred := ... }`
    `theorem myPredProof [Bytes.Invariants.Def]: HpkePred.LocalProof myPred := .single fun usage ... => ...`
  and are combined with `combine% part HpkePred, HpkePred.Lawful from ...`.
-/

module

public import DySlop.Lib.HPKE.Lemmas
public meta import DySlop.Lib.Utils.SplitFunction

open DY
open DySlop.SplitFunction
open DySlop.SplitPredicate

namespace DySlop.HPKE

variable [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def]

/-- Port of `split_hpke_predicate_params`. -/
@[expose, reducible]
public
def HpkePred.splitParams: SplitPredicate.Params where
  KeyUsage := String × Bytes
  getTag usage := some usage.1
  -- the message, the info, the associated data
  Data := Bytes × Bytes × Bytes
  LocalPred := HpkePred
  apply lpred := fun [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] usage data tr =>
    HpkePred.Pred (self := lpred) usage data.1 data.2.1 data.2.2 tr
  dataWellFormed := fun [Bytes.WellFormed.Def] tr data =>
    data.1.WellFormed tr ∧ data.2.1.WellFormed tr ∧ data.2.2.WellFormed tr
  LocalPredMono := fun [Bytes.Invariants.Def] lpred =>
    lpred.Mono
  apply_mono := fun [Bytes.Invariants.Def] _ h [Bytes.WellFormed.mono.Proof] [Bytes.usage.mono.Proof] [Bytes.label.mono.Proof] usage data tr1 tr2 h_wf h_le h_pred =>
    h usage data.1 data.2.1 data.2.2 tr1 tr2 h_wf.1 h_wf.2.1 h_wf.2.2 h_le h_pred

/-- Local HPKE predicates for the usage tags `tags` (DY*'s `list (string & hpke_crypto_predicate)`). -/
public
abbrev HpkePred.Local (tags: List String) := HpkePred.splitParams.Local tags

/-- The HPKE predicate defined by local HPKE predicates (DY*'s `mk_global_crypto_predicate split_hpke_predicate_params`). -/
public
def HpkePred.Local.pred {tags: List String} (l: HpkePred.Local tags)
  [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]
  (usage: String × Bytes) (msg info ad: Bytes) (tr: ProofTrace)
  : Prop
:=
  SplitPredicate.Params.Local.pred l usage (msg, info, ad) tr

public
theorem HpkePred.Local.pred_single
  {tag: String} (lpred: HpkePred)
  [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]
  (usage: String × Bytes) (msg info ad: Bytes) (tr: ProofTrace)
  : usage.1 = tag →
    HpkePred.Local.pred (Locals.single (tag := tag) lpred) usage msg info ad tr =
    HpkePred.Pred (self := lpred) usage msg info ad tr
:= fun h =>
  SplitPredicate.Params.Local.pred_single HpkePred.splitParams lpred usage (msg, info, ad) tr (by simp [h])

/-- Port of `has_hpke_predicate`. -/
@[has_suffix hpkePred]
public
class HpkePred.Has [HpkePred] {tags: List String} (l: HpkePred.Local tags): Prop where
  pred_eq:
    ∀ [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (usage: String × Bytes) (msg info ad: Bytes) (tr: ProofTrace),
      usage.1 ∈ tags →
      HpkePred.Pred usage msg info ad tr = l.pred usage msg info ad tr

public
instance HpkePred.Has.ofHasStep
  [HpkePred] {tags1 tags2: List String} (l1: HpkePred.Local tags1) (l2: HpkePred.Local tags2)
  [HasStep l1 l2] [h: HpkePred.Has l2]
  : HpkePred.Has l1
where
  pred_eq usage msg info ad tr h_tag := by
    rw [h.pred_eq usage msg info ad tr (HasStep.mem_tags l1 l2 _ h_tag)]
    exact SplitPredicate.Params.Local.pred_of_hasStep _ l1 l2 usage (msg, info, ad) tr _ rfl h_tag

/-- Port of `mk_hpke_predicate`. -/
@[instance_reducible]
public
def HpkePred.ofLocal {tags: List String} (l: HpkePred.Local tags): HpkePred where
  Pred := l.pred

/-- Port of `mk_hpke_predicate_correct`. -/
public
theorem HpkePred.ofLocal_has {tags: List String} (l: HpkePred.Local tags):
  letI := HpkePred.ofLocal l
  HpkePred.Has l
:= by
  letI := HpkePred.ofLocal l
  exact ⟨fun _ _ _ _ _ _ => rfl⟩

/-- Local HPKE predicates stay true when the trace grows. -/
public
abbrev HpkePred.LocalProof [Bytes.Invariants.Def] {tags: List String} (l: HpkePred.Local tags): Prop :=
  SplitPredicate.Params.Local.Mono l

public
theorem HpkePred.LocalProof.single
  [Bytes.Invariants.Def] {tag: String} {lpred: HpkePred}
  : lpred.Mono →
    HpkePred.LocalProof (Locals.single (tag := tag) lpred)
:=
  Locals.All.single (prop := fun _ lpred => HpkePred.splitParams.LocalPredMono lpred)

public
theorem HpkePred.LocalProof.combine
  [Bytes.Invariants.Def] {n: Nat} (ls: Fin n → (tags: List String) × HpkePred.Local tags)
  : (∀ id, HpkePred.LocalProof (ls id).2) →
    HpkePred.LocalProof (Locals.combine ls)
:=
  Locals.All.combine

/-- Port of the `pred_later` field of `mk_hpke_predicate`. -/
public
theorem HpkePred.LocalProof.toGlobal
  [Bytes.Invariants.Def] {tags: List String} {l: HpkePred.Local tags}
  : HpkePred.LocalProof l →
    letI := HpkePred.ofLocal l
    HpkePred.Lawful
:= by
  intro h
  letI := HpkePred.ofLocal l
  exact ⟨fun usage msg info ad tr1 tr2 h_msg h_info h_ad h_le =>
    SplitPredicate.Params.Local.Mono.pred_mono _ l h usage (msg, info, ad) tr1 tr2 ⟨h_msg, h_info, h_ad⟩ h_le⟩

combine% component HpkePred := HpkePred

combine% component HpkePred.Lawful := HpkePred.Lawful

end DySlop.HPKE

namespace DY.Meta.CombineMacro

macro_rules
  | `(command| combine_one% $kind HpkePred $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let baseParams := #[← `(bracketedBinder| [DY.Bytes.Def]), ← `(bracketedBinder| [DY.ExecTrace.Def]), ← `(bracketedBinder| [DY.ProofTrace.Def])]
    let params := if toplevel then params else baseParams ++ params
    return Lean.mkNullNode <| ← DySlop.SplitFunction.Combine.mkCombine toplevel params sources.getElems {
      name := `hpkePred
      localTypeName := ``DySlop.HPKE.HpkePred.Local
      mkTopLevel := DySlop.SplitFunction.Combine.globalInstances
        ``DySlop.HPKE.HpkePred ``DySlop.HPKE.HpkePred.ofLocal ``DySlop.HPKE.HpkePred.Has ``DySlop.HPKE.HpkePred.ofLocal_has
    }

macro_rules
  | `(command| combine_one% $kind HpkePred.Lawful $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let baseParams := #[← `(bracketedBinder| [DY.Bytes.Def]), ← `(bracketedBinder| [DY.ExecTrace.Def]), ← `(bracketedBinder| [DY.ProofTrace.Def]), ← `(bracketedBinder| [DY.Bytes.Invariants.Def])]
    let params := if toplevel then params else baseParams ++ params
    return Lean.mkNullNode <| ← DySlop.SplitFunction.Combine.mkProofCombine toplevel params sources.getElems {
      name := `hpkePredProof
      refereeName := `hpkePred
      localProofName := ``DySlop.HPKE.HpkePred.LocalProof
      combineName := ``DySlop.HPKE.HpkePred.LocalProof.combine
      mkTopLevel := DySlop.SplitFunction.Combine.globalProofInstance
        ``DySlop.HPKE.HpkePred.Lawful ``DySlop.HPKE.HpkePred.LocalProof.toGlobal
    }

end DY.Meta.CombineMacro
