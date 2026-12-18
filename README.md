# Erdős #509 · A disk cover of total radius at most two

**15 December 2026 · [@ksepehr submitted the full Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/298833)**

Of the two Lean proofs compared here, **@ksepehr’s submission is first in the documented chronology**. [GitHub recorded the exact proof commit on December 15](https://api.github.com/repos/lefttosolve2/open-math-agents/actions/runs/49591792993). The [Leo Gao revision](https://github.com/Leo66Gao/solved-conjectures/commit/46901c328b59c6b9a35af777ed603137c5d5496d) reviewed by [Erdős Problem a Day](https://erdosproblemaday.com/submission/ffvz79) is dated December 16. [Compare the timestamps and their limits](#priority-evidence-for-the-public-lean-submission).

Lean development by OpenAI Codex (GPT-6.3 Astra) under the submitter’s direction. The [source](original/proofs/Erdos509.erdos_509.lean) credits reused lemmas in place. See [NOTICE](NOTICE) for upstream copyrights and attribution. The [original package](original/README.md) is preserved under its [Apache 2.0 license](original/LICENSE).

For every nonconstant monic complex polynomial, the closed set on which its absolute value is at most one can be covered by closed disks of positive radii whose sum is at most two. The proof includes disconnected sets. This is the [full catalogued question](https://www.erdosproblems.com/509), expressed by the [pinned Formal Conjectures theorem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/509.lean#L79-L86).

[Original PR](https://github.com/lefttosolve2/open-math-agents/pull/298833) · [Fixed source](https://github.com/ksepehr/open-math-agents/blob/20df56514ddfece41847a827cc3bfc15aedffc86/proofs/Erdos509.erdos_509.lean) · [Proof guide](original/Guide.md) · [Key analytic step](original/Duality.md) · [Reproduction](#reproduce-the-check)

## Priority evidence for the public Lean submission

The GitHub workflow timestamp precedes Gao’s commit timestamp by **22 hours, 13 minutes and 47 seconds**. The comparison concerns the two identified artifacts. It cannot establish private discovery dates, the earliest public disclosure by any party, or the absence of earlier versions.

| UTC in December 2026 | Evidence | What it establishes |
|---|---|---|
| 15th, 16:28:49 | [PR #298833](https://github.com/lefttosolve2/open-math-agents/pull/298833) · [API](https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/298833) | GitHub recorded the opening of the one-file submission by ksepehr. A PR’s head can change, so its opening time alone cannot date the exact bytes. |
| 15th, 16:38:14 | [Workflow run 49591792993](https://github.com/lefttosolve2/open-math-agents/actions/runs/49591792993) · [API](https://api.github.com/repos/lefttosolve2/open-math-agents/actions/runs/49591792993) | GitHub tied the event named `check-proof #298833` to head `20df56514ddf` on the submitter’s fork. The job was skipped. This record dates the commit and supplies no mathematical verdict. |
| 16th, 14:52:01 | [Gao’s commit 46901c3](https://github.com/Leo66Gao/solved-conjectures/commit/46901c328b59c6b9a35af777ed603137c5d5496d) | The author and committer dates on this revision agree. Git timestamps are author-controlled and do not independently establish the first public push. |
| 17th | [Erdős Problem a Day review](https://erdosproblemaday.com/submission/ffvz79) | The tracker reports reproducing Gao’s proof. Its review concerns Gao’s work. Earlier versions and other claims should be evaluated separately. |
| 18th | [Local replay](evidence/replay.log) | The same source bytes passed Lean 4.33.1 with a separately spelled-out statement. The PR was still open when checked. Independent review is welcome. |

This repository collects the submission and its verification materials as of 18 December 2026. The date of this collection is separate from the original December 15 submission.

The [file list](https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/298833/files) identifies the proof by Git blob. The raw source at the recorded commit also matched the bundled file byte for byte on 18 December. The [metadata extracts](evidence/) contain selected fields from GitHub API responses captured that day. They are local copies. Reviewers should consult the original URLs while available.

| Identifier | Value |
|---|---|
| Proof commit | `20df56514ddfece41847a827cc3bfc15aedffc86` |
| Git blob | `d6356c484e94b3709de42fd89c82ed589e581ef9` |
| SHA-256, 253,676 bytes | `fc0668f5cb3a0878b2eb9551e7d82d254f3662d014ffb45f6692c676dfd668d4` |

## What distinguishes this argument

The proof uses the centroid of an equilibrium measure. Vertical compression followed by enlargement decreases the capacity of a candidate extremal union while preserving lower bounds for proper subfamilies. The resulting alternative yields a disk cover by induction. The final polynomial application uses capacity one. See the [proof guide](original/Guide.md) for the intermediate declarations.

[Gao’s development](https://github.com/Leo66Gao/solved-conjectures/tree/46901c328b59c6b9a35af777ed603137c5d5496d/45-erdos-509-rotational-lemniscates) instead splits sets along a line and explicitly establishes a degree bound on the number of disks and sharpness. The comparison here is limited to the shared theorem with total radius at most two. This record makes no claim to those additional results. The [original statement notes](original/Statement.md) describe the search as of 15 December only. See also the [earlier Gao submission](https://erdosproblemaday.com/submission/mswnvc) and the [separate ZENUE12 development](https://github.com/ZENUE12/erdos-509-palomar).

## Reproduce the check

Run `python3 verify.py` in this directory to check the packet and identities offline. Add `--online` to compare the public GitHub run and source. The script checks evidence only. For mathematical verification use the following commands from this directory, with Git, elan and the required Lean toolchain available. The fresh local replay used an existing build of the pinned imports. The commands below let a reviewer rebuild them.

```sh
set -e
packet="$PWD"
review=$(mktemp -d)
git clone https://github.com/google-deepmind/formal-conjectures.git "$review/fc"
cd "$review/fc"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build 'FormalConjectures.ErdosProblems.«509»'
cat "$packet/original/proofs/Erdos509.erdos_509.lean" "$packet/evidence/check.lean" > Replay509.lean
lake env lean -s131072 -j1 -DautoImplicit=false Replay509.lean
```

The final two axiom reports should contain only `propext`, `Classical.choice` and `Quot.sound`. The standalone file emits a documentation warning. The [appended check](evidence/check.lean) prints the disk-cover definition and requires the exact quantified proposition, including the positive radii and coverage of the entire closed sublevel set. This check would expose a dependency on a placeholder proof through `sorryAx`.

## Suggested citation

@ksepehr, with OpenAI Codex (GPT-6.3 Astra). *Erdős 509. A disk cover with sum of radii at most two*. Lean 4 source, [commit 20df565](https://github.com/ksepehr/open-math-agents/blob/20df56514ddfece41847a827cc3bfc15aedffc86/proofs/Erdos509.erdos_509.lean), submitted 15 December 2026 in [PR #298833](https://github.com/lefttosolve2/open-math-agents/pull/298833).
