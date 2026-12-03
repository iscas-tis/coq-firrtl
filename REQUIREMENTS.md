# REQUIREMENTS for [Fixed-Point Semantics and Verified Lowering Transformations for FIRRTL] Artifact

This document specifies the exact hardware and software prerequisites, as well as the **strict step-by-step commands** to build and validate the artifact natively.

## 1. Hardware Requirements
- **Minimum RAM**: 8 GB
- **Disk Space**: **5 GB** free space (required for Rocq build intermediates, `opam` switch, and the large FIRRTL benchmark files)

## 2. Base System Requirements
- **Linux**: Ubuntu 22.04 LTS (or Debian 11/12)
- **macOS**: Monterey (12) or later (Intel/Apple Silicon)

**Required system tools** (install via `apt` or `brew` before proceeding):
- `git`
- `make`, `gcc`, `g++` (build essentials)
- `opam` (OCaml Package Manager) **version 2.1.0 or higher**

## 3. Setting Up the Rocq / OCaml Environment

The tested environment uses Rocq 9.2.0, MathComp 2.6.0, OCaml 4.14.2, and Dune 3.23.1. Create a dedicated opam switch:

```bash
# 1. Initialize opam if not already done
opam init --disable-sandboxing
eval $(opam env)

# 2. Create and activate the switch
opam switch create rocq920-ocaml4142 ocaml-base-compiler.4.14.2
eval "$(opam env --switch=rocq920-ocaml4142)"

# 3. Add the official Rocq opam repository
opam repo add rocq-released https://rocq-prover.org/opam/released
opam update

# 4. Install the tested dependencies (exact versions)
opam install -y \
    rocq-prover \
    rocq-core=9.2.0 \
    dune=3.23.1 \
    rocq-mathcomp-ssreflect=2.6.0 \
    rocq-mathcomp-algebra=2.6.0 \
    rocq-mathcomp-finite-group=2.6.0

# 5. Confirm the active version
rocq -v
```

If the switch already exists, skip its creation and activate it with the
`opam env` command above.

## 4. Fetching Large Files (Optional, only for the XiangShan benchmark)

Our repository contains multiple small/medium `.fir` benchmark files directly under `src/ocaml/demo/`. You can **skip this entire section** and still successfully build the project on the smaller examples.

The only file that exceeds GitHub's 100 MB limit is the large **"XiangShan"** benchmark (200+ MB), which is stored via Git LFS. 
**Only follow the commands below if you intend to run the XiangShan compilation test.**

```bash
# 1. Ensure Git LFS is installed on your system
# (macOS: brew install git-lfs / Ubuntu: sudo apt install git-lfs)

# 2. Initialize LFS (only needed if you haven't used it before)
git lfs install

# 3. Fetch the specific large benchmark files
git lfs pull
```

## 5. Building the Project and Running the Smoke Test (Native)

From the repository root, activate the switch and run the smoke test:

```bash
eval "$(opam env --switch=rocq920-ocaml4142)"
./build_and_run.sh
```

The script regenerates the Makefile, rebuilds the Rocq proofs and extracted
OCaml code, and runs `FormalSimple.fir`. It uses `src/ocaml_try` for the
Dune build.

## 6. Expected Output of the Smoke Test

If successful, the terminal will output the lowered circuit. For example
(timings and port order may differ):

```bash
after lowerTypes :
circuit 0 : 
  module 0 : 
    input _0_0 : Clock
    input _1_0 : UInt<1>
    input _2_0 : UInt<10>
    input _2_1 : UInt<10>
    output _2_2 : UInt<10>
    node _3_0 = and(_2_0, _2_1)
    _2_2 <= _3_0
lowerTypes time : 0.000005s

after expandWhens :
circuit 0 : 
  module 0 : 
    input _0_0 : Clock
    input _1_0 : UInt<1>
    input _2_0 : UInt<10>
    input _2_1 : UInt<10>
    output _2_2 : UInt<10>
    node _3_0 = and(_2_0, _2_1)
    _2_2 <= _3_0
expandWhens time : 0.000018s
total time : 0.000031s

FIRRTL version 2.0.0
circuit FormalSimple : 
  module FormalSimple : 
    input clock : Clock
    input reset1 : UInt<1>
    input io_a : UInt<10>
    input io_b : UInt<10>
    output io_y : UInt<10>
    node _io_y_T = and(io_a, io_b)
    io_y <= _io_y_T
🎉 Smoke test completed successfully!
```

Also, a new file `FormalSimple.lo.fir` will be generated in the same directory as the input file.

## 7. Testing Other Benchmarks (Optional)

The repository contains **130 FIRRTL programs** under `src/ocaml/demo/`. After
running the smoke test, use the same executable for other inputs:

```bash
cd src/ocaml_try
./_build/default/generate_lofir.exe ../ocaml/demo/your_target.fir
```

**Large File Warning**: If you wish to test the "XiangShan" benchmark (200+ MB), please ensure Git LFS is installed and run `git lfs pull` first (see Section 4).

## 8. Expected Execution Time

**Smoke test**: **~1–3 minutes** (on a modern 8-core machine).
- Rocq compilation: ~1–3 min
- OCaml extraction & build: ~10 sec
- Demo execution: < 1 sec