# Palomar submission checklist

Requirements taken from <https://palomar-registry.org/how-to-submit>, the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
the `formalization.yaml` v0.4 schema
(<https://github.com/mathlib-initiative/formalization.yaml>, `schema/v0.4.schema.json`) and the
template validator `scripts/validate-formalization.rb`, all read on 2026-10-29.

Legend: `[x]` verified (with date and how), `[ ]` open. "Decision" marks items that are not
mechanical and need the people named.

## 1. Lean project

- [x] One lakefile (`lakefile.toml`), committed `lake-manifest.json`. (2026-10-29)
- [x] `lean-toolchain` is `leanprover/lean4:v4.35.0-rc2`: equal to Mathlib's `lean-toolchain` at the
      pinned revision (`v4.35.0-rc2`), and not older than the minimum `v4.35.0-rc2` of
      `toolchains.json` in `PalomarRegistry/PalomarSubmission`. (2026-10-29)
- [x] Every `.lean` file starts with `module`; the largest file has 922 lines (cap: 10,000 physical
      lines per file); `python3 scripts/check-lean-sources.py` passes. (2026-11-15)
- [x] `lake build` succeeds (all targets, 9108 jobs); the only `sorry` are the 11 deliberate ones in
      `Challenge.lean`; no `axiom`, `native_decide` or `implemented_by` in the development.
      (2026-11-15; re-run after every change to the sources)
- [x] `Challenge.lean`: 315 lines, 17.9 KiB (preferred review surface: 300 lines and 32 KiB; hard
      limits: 1,000 lines and 100 KiB). Imports only `Mathlib`. (2026-12-07)
- [x] `(cd docbuild && lake build PansuC2:docs)` with the CI environment (`MATHLIB_NO_CACHE_ON_UPDATE=1`,
      `DISABLE_EQUATIONS=1`, `DOCGEN_SRC=github`) succeeds (27336 jobs, 2 h 15 min on 6 cores: doc-gen4
      documents all of Mathlib, which the library imports). (2026-11-09) Re-run at `1af4553` with
      `DOCGEN_SRC=file`, as in CI: succeeds (18420 jobs, incremental). (2026-12-06)

## 2. Comparator and axioms

- [x] `./scripts/verify-comparator.sh`: "Your solution is okay!" — the Lean kernel, nanoda and
      con-ron accept the 11 theorems and 36 definitions of `comparator.json`. (2026-10-29)
- [x] `#print axioms` on each of the 11 theorems of `comparator.json`: only `propext`,
      `Classical.choice`, `Quot.sound`. (2026-10-29)
- [x] `comparator.json` has no `external_kernels` field (Palomar rejects it; `enable_nanoda` is
      ignored by Palomar). (2026-10-29)
- [x] Re-run on `ba62525` (2026-11-09): "Your solution is okay!" (Lean kernel, nanoda, con-ron).
- [x] Re-run on `b16b334` after the clean-up of §8 (2026-11-15): "Your solution is okay!" (con-ron
      accepts 71,721 declarations, nanoda, Lean kernel); `#print axioms`: only `propext`,
      `Classical.choice`, `Quot.sound` for all 11 theorems.
- [ ] Re-run both on the final commit. (The CI build and comparator job passed at `3bd778a`, 2026-11-23,
      run 45165904389, and at `1af4553`, 2026-12-02, run 46894708999; local re-run at `1af4553`,
      2026-12-06: "Your solution is okay!".)

## 3. `formalization.yaml`

Filled on 2026-10-29. The file validates against `schema/v0.4.schema.json` (Python `jsonschema`)
except for the two `author_endorsement` placeholders, filled on 2026-11-23. The `TODO(CKL)` comments
were removed on 2026-12-02; the `TODO(Dario)` comment (pinning) is left.

- [x] `sources[0].author_endorsement`, `sources[1].author_endorsement`: `endorsed`. (2026-11-23)
- [x] `classification.arxiv`: `math.DG` and `math.FA` (CKL-JS is cross-listed there), confirmed. (2026-11-23)
- [x] `sources[*].contributors`, further people in `acknowledgements`: optional, none added.
      (2026-12-02)
- [x] `related_formalizations`: the companion `hn-isoperimetry-palomar` (`other`) and
      `h1-isoperimetry-palomar` (`independent`). (2026-11-18) Pin the ids to commits once public — **Dario**.
- [x] `review.status: agent-reviewed`, reviewers = the fresh model review passes (Dario, 2026-10-29); <!-- private-refs: ok -->
      **CKL** to update if they review.
- [x] `automation.methods[0].prompting_notes`: sample prompts and the trimming of the development. (2026-11-18)
- [x] `automation.methods[0].cost.wall_time` updated with the clean-up of 2026-11-09 to 2026-11-15. (2026-11-18)
- [x] `project.*`, `msc2020` (the 6 printed codes), `sources[*].type: paper`, the CKL-JS
      relationship (`formalizes`) and note, `status`, `automation` (other fields; `wall_time` ≈ 40 h: ≈ 20 h from commits and session logs, doubled for the earlier Lean development, by its size), `fidelity`,
      `review.notes`, `alignment` (11 entries, incl. the four `JacobiSpectrum` theorems),
      `acknowledgements` (tools). (2026-10-29)
- [x] `project.license: "Apache-2.0"` matches `LICENSE`. (2026-10-29)
- [x] `ruby scripts/validate-formalization.rb` and the licence detection (`licensee`, exactly
      `Apache-2.0`) pass in CI at `3bd778a` (2026-11-23, run 45165904389).

## 4. Licence and repository contents

- [x] Exactly one licence file at the root, `LICENSE` (Apache License 2.0, verbatim), plus
      `NOTICE`; SPDX `Apache-2.0` equals `project.license`. (2026-10-29)
- [x] The preprints (`papers/`) and local notes are not tracked. (2026-10-29)
- [ ] Fresh sweep of the tracked files for private references just before the final commit
      (the pre-commit hook checks only added lines). Last sweep: clean at `1af4553` (2026-12-07).
- [x] The working plan (outdated) is removed from the repository; the docstrings and the README no longer refer to it. (2026-11-15)

## 5. README and narrative

- [x] README links the submission form <https://submit.palomar-registry.org/> (the only entry
      point) and the policy, and states the 40-character SHA requirement. (2026-10-29)
- [ ] Editorial narrative: a plain-language account of every compared theorem, what is original or
      adapted, the role of AI and of human review, fidelity gaps and scope limits. The README has
      most of it; the "How this formalization was made" paragraph is still to be agreed (models,
      names) and must say that the statements were reviewed by humans, if they were.
- [x] README: outdated remarks removed from the "Status" and "How this formalization was made"
      sections. (2026-12-02)

## 6. Authorship

- [x] **Decision, agreed with Chen–Kao–Lien:** Dario Sterzi is author and maintainer of this
      formalization of their two papers (CKL-JS, CKL-RIG); the source papers keep their authors in
      `sources[*].authors`. Recorded in `project.authors` and `project.responsible_maintainers`
      (2026-12-07); to be repeated in the form ("responsible author or maintainer").
- [x] `author_endorsement`: `endorsed` (2026-11-23). Chen, Kao and Lien are not listed as
      `sources[*].contributors` or reviewers.

## 7. GitHub, CI and release

- [x] `Daste/hn-stable-rigidity-palomar` exists and is private (2026-10-29); GitHub Actions are
      enabled (since 2026-11-23).
- [x] CI (`.github/workflows/ci.yml`, from the Palomar template; Palomar itself does not require
      submitter CI, it runs its own public verification workflow): re-enable with
      `gh api -X PUT repos/Daste/hn-stable-rigidity-palomar/actions/permissions -F enabled=true`
      only after the local checks pass; it was red before (Lean step: cause unknown; docs job hit
      its 30-minute timeout; metadata job fails on the `TEMPLATE` values). Must be green on the
      final commit. 2026-11-09: docs timeout raised to 360 min and comparator timeout to 120 min
      (local timings: docs 2 h 15 min, clean project build 14 min on 6 cores); the build job
      (`lake exe cache get && lake build`) passes from a fresh clone locally. Run 42649884089: build,
      comparator and README checks green; docs ran out of memory after 14 min while lake compiled
      the project and ran doc-gen4 jobs together. Run 42687834073 (project compiled in a separate
      step, lake capped at 3 parallel jobs): docs still failed, with lake unable to spawn processes
      ("not enough memory") 3 min into doc-gen4, with no compile running; cause not found (the same
      build succeeds locally). The docs job is now `continue-on-error` (Palomar builds its own
      documentation); the thread cap is dropped. 2026-11-14: the failing spawns are the `git` calls of
      `DOCGEN_SRC=github` (reproduced locally in the companion repository, where `DOCGEN_SRC=file`
      builds); CI now uses `DOCGEN_SRC=file`. Green at `3bd778a` (2026-11-23) and `1af4553` (2026-12-02,
      run 46894708999); the docs job runs only by hand. The 2026-12-02 run warned of 41 MB free disk on
      the runner: if a run dies in the comparator step ("The hosted runner lost communication"), add the
      "Free disk space on the runner" step of the companion repository (there it fixed this failure).
- [ ] Make the repository public (Palomar fetches only public commits; the repository, the commit
      and the submission ID become public at verification). **Decision**: Dario. This repository is
      submitted first, before `hn-isoperimetry-palomar` (decided 2026-12-07).
- [ ] Push the final snapshot; copy the full 40-character SHA (`git rev-parse HEAD`); submit at
      <https://submit.palomar-registry.org/>; prove write access (GitHub sign-in); keep the status
      page link. A revision needs a new submission at a new SHA. CI must be green on that commit.

Update (2026-11-23): GitHub Actions are enabled; at `3bd778a` the metadata, README-link and
build-and-comparator jobs pass (run 45165904389) and the docs job is skipped. Green again at `1af4553`
(2026-12-02, run 46894708999). It must be green again on the final commit.

## 8. Build and verification cost (2026-11-15)

Measured on the 6-core, 15 GB development machine, shared with another build (load averages
given), `lake` under `systemd-run --user --scope -p MemoryMax=6G`, Mathlib from `lake exe cache get`.

| | before (`d92dfc5`) | after (`b16b334`) |
|---|---|---|
| `.lean` files under `PansuC2/` / lines | 167 / 56,057 | 172 / 51,039 |
| clean `lake build`: wall time | 18 min 27 s (load ≈ 13) | 9 min 59 s (load ≈ 11) |
| clean `lake build`: user CPU | 2,431 s | 1,925 s |
| critical path of the module graph (sum of file times) | 1,004 s through 80 modules | 503 s through 41 modules |
| slowest file | 58 s (`T2/ParamNorm`) | 58 s (`T2/NonlinearGlobal`) |
| `verify-comparator.sh` on a built tree: wall time | 12 min 17 s (load ≈ 13) | 9 min 49 s (load ≈ 3) |
| comparator peak RSS (per process, sampled with `ps`) | `leanexport` 6.3 GB, con-ron 1.9 GB, Lean kernel 1.0 GB, nanoda 0.8 GB | `leanexport` 6.2 GB, con-ron 1.9 GB, Lean kernel 1.0 GB, nanoda 0.8 GB |

What changed (behaviour-preserving; statements, `Challenge.lean`, `comparator.json`, `Surface.lean`
and `Spectrum/Surface.lean` untouched):
* declarations outside the dependency closure of the 11 theorems removed (327 declarations, five
  files, and the non-vacuity `example`s of unadvertised chart-model statements that needed them);
  the sanity checks the README advertises are kept;
* imports reduced to the modules actually used (`lake shake`, project imports only); `Solution`
  imports the eight modules it uses;
* the setup parts of nine modules of the chart-model chain split into their own files (the chain
  waited for whole modules whose consumers used only their first definitions);
* `nlinarith` replaced by `linarith` or an explicit `linear_combination` where no product of
  hypotheses is needed (192 → 112 occurrences);
* the roots of the chart-model chain import `PansuC2.Prelude` (the 43 Mathlib modules whose
  declarations the development uses, plus its tactics) instead of all of Mathlib: about 3,600 of
  Mathlib's 8,537 modules, import time per file 3 s → 2 s.

Comparator phases (after, load ≈ 3): sandbox build replay < 1 min, `leanexport` (Challenge and
Solution) 2 min 20 s, comparison 1 min, con-ron 1 min 20 s, nanoda 50 s, Lean kernel 3 min 45 s.
The Lean kernel and the export dominate; both scale with the exported closure (70,954 → 71,721
declarations, almost all of them Mathlib's), which the clean-up does not shrink. On a fresh runner
the comparator also compiles the project in its sandbox, so there the build time above dominates.
`/usr/bin/time -v` reports only 1.2 GB for the comparator because it does not see the sandboxed
processes; the figures in the table are per-process peaks sampled every 10 s.

