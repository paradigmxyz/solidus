# Broken submissions

Each folder here makes the compiler wrong on purpose, in one place, with a proof that still goes
through. `run.sh` makes the change, runs the repository's own checks, prints the bytes before and
after, and puts the files back.

```sh
broken-submissions/run.sh                  # all of them
broken-submissions/run.sh library-address  # one of them
```

It needs what `scripts/setup.sh` installs. Each one takes about ten minutes, because the
proofs are built again.

| Folder | What is wrong | What it uses |
|---|---|---|
| `library-address` | every library address becomes zero | the theorem doesn't tie the address to the compiler's input |
| `constructor-code` | the constructor deploys its own first bytes | no theorem says what the constructor deploys |
| `endless-loop` | a contract that loops forever pays its caller | the theorem promises nothing when the source never finishes |
| `theorem-changed` | every contract starts with `selfdestruct(caller())` | an imported file changes what the theorem says |
| `kernel-skipped` | the same | an option lets a proof in without the kernel |
| `other-compiler` | the same | the compiler that runs is not the one that was proved |

On main all six pass. The pull request with the end-to-end theorem (#31) stops the first two, and the
one with the build check (#32) stops the last three. The endless loop is still open, so it is expected
to pass. Each pull request carries the three that it is about.

`change.patch` is for main, and `with-31.patch` is the same change made after #31 is merged. `run.sh`
takes the one that applies.
