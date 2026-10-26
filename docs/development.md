# Developing Felix

Start with the [README](../readme.md#development) for the repository map and
routine commands. Read [proof checking and cache reuse](implementation.md) before
changing proof authority, preparation, or persistent reuse. The [CLI guide](cli.md)
describes runtime options and diagnostics; the [benchmark guide](../benchmark/readme.md)
covers profiling and performance measurements.

Python 3 is needed for the optional ATP comparison, formation summaries, library
website, and benchmark tools, in addition to the dependencies in the README.

## Build configurations

| Command | Build mode |
| --- | --- |
| `make build`, `make test`, `make spike`, `make lib` | O2 in `.stack-work-o2` |
| `make build-fast` | O0 in `.stack-work-fast` |
| `make profile` and other instrumented profiling targets | O2 with profiling in `.stack-work-profile-o2` |

To run the O0 executable or select it for tests:

```sh
stack --stack-yaml stack-fast.yaml exec felix -- library/set.tex
STACK_YAML=stack-fast.yaml make test-fast
```

`test-fast` selects tests; it does not change compilation settings.

Keep the build directories separate: changing optimization with `--fast` or
`--ghc-options=-O…` in an existing directory may reuse objects compiled at the
previous level.

## Tests

| Command | Scope |
| --- | --- |
| `make test-fast` | Deterministic unit and golden checks |
| `make test-acceptance` | Slower verification and real-prover acceptance checks |
| `make test` | Both suites |

All three also run the dependency/API boundary checks and the private
obvious-inference bridge checks.

Review output differences before accepting golden updates with `make golden`.

`make check-boundaries` checks kernel dependency restrictions and attempts to
forge checked evidence through the public Haskell API. Use `make check-imports`
for dependency checks without compiling Haskell.

`make check-tools` separately checks the verification launcher, library website,
ATP comparison tool, and runtime startup probe. Benchmark harness tests live
with their [respective benchmarks](../benchmark/readme.md).

## Library verification

Use `make spike` during implementation work; reserve `make lib` for potentially
breaking changes and library integration. The full check can take several minutes.

| Command | Library root | Reused store |
| --- | --- | --- |
| `make spike` | `library/topology/urysohn/chain.tex` | `.cache/spike.sqlite` |
| `make lib` | `library/everything.tex` | `.cache/library.sqlite` |

Create the store's parent directory first (`mkdir -p .cache` for the defaults).
Override the path with `FELIX_STORE`. To share it with a direct CLI call, pass
`--store PATH`; otherwise the CLI uses a separate XDG cache store.

`make lib-refresh` and `make spike-refresh` explicitly discard the selected
store before verification. Ordinary targets reject an incompatible store
instead of silently resetting it. All four targets also check render hints.

Choose one verification policy per invocation, including with `make -j`;
`all` includes `lib`. Pass additional options through `FELIX_VERIFY_FLAGS`.
These are literal, shell-quoted arguments without shell expansion; they cannot
override store policy.

```sh
make spike FELIX_VERIFY_FLAGS='--store-report --prover-jobs 2'
```

`make lib` uses the CLI's automatic concurrency defaults unless `FELIX_JOBS`
is explicitly set. `make spike` defaults to `FELIX_JOBS=8`. Setting this variable
passes `--jobs` to Felix; component-specific options in `FELIX_VERIFY_FLAGS`
override their respective limits. See [resource limits](cli.md#concurrency-and-resource-limits).
