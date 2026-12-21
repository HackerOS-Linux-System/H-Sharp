import "std/shell" for Sh
import "std/util" for Args

var h = Args.list.count > 0 ? Args.list[0] : "h#"
var dir = Sh.capture("cd " + Sh.q(Sh.scriptDir) + " && pwd").trim()
var out = Sh.capture(Sh.q(h) + " test " + Sh.q(dir + "/test_mode/harness.h#") + " 2>&1")
var want = [
  "test fails_twice ...",
  "assertion failed in fails_twice: assert_eq: left=1 right=2",
  "assertion failed in fails_twice: assert_true",
  "test passes ... ok",
  "skipped skipped_one: not today",
  "test panics ...",
  "test result: FAILED. 4 run; 2 failed; 1 skipped"
]
var bad = 0
for (w in want) {
  if (!out.contains(w)) {
    System.print("FAIL: brak w wyniku: " + w)
    bad = bad + 1
  }
}
if (bad > 0) {
  System.print(out)
  Fiber.abort("%(bad) oczekiwań niespełnionych")
}
System.print("test mode: OK (%(want.count) oczekiwań)")
