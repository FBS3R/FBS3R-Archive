# Hopf–Bell Lean 4 verification v0.2

Continuation of the formal verification of the confirmed PRA(2) source.
Read **PHASE_II_VERIFICATION_REPORT.md** for the result and
**TRACEABILITY.md** for the exact statements and limits. The TeX and
orchestration files are included unchanged. The Phase I archive was not
replaced.

## Reproduce

Install Lean via elan, or put Lean 4.19.0 and Lake on PATH. The toolchain
and full Lake manifest are pinned. A network connection is needed to obtain
the listed dependencies and their optional compiled cache.

```sh
export XDG_CACHE_HOME="$PWD/.cache"
lake exe cache get
lake build
python3 audit_all.py
lake env lean Audit.lean
```

The cache supplies compiled **dependencies only**. All project sources
are rebuilt on extraction; no project binaries are included. When rerunning
in an already built project, remove only the project-local `.lake/build`
before a clean build. On a constrained computer, the `[clean target]` order
in `build.log` can be used to build modules serially before `lake build`.

- `phase_i_replay.log`: baseline source replay.
- `phase_ii_integrated.log`: integrated v0.2 build before the clean replay.
- `build.log` and `axiom_audit.txt`: clean verification and dependencies.
- `declarations.json`: exact public theorem inventory with source positions.
- `remaining_obligations.json` and `CONTINUATION.md`: specific remaining work.
