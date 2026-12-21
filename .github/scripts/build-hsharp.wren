import "io" for File, Directory
import "std/shell" for Sh
import "std/util" for Args

var Entry = "source-code/cli/src/main.h#"
var args = Args.list
if (args.count == 0) Sh.die("użycie: build_hsharp.wren <plik-wyjściowy> [opcje bit build]")
var out = args[0]
var extra = []
for (i in 1...args.count) extra.add(Sh.q(args[i]))
var stages = Num.fromString(Sh.envOr("HSHARP_STAGES", "1"))
var sudo = Sh.capture("id -u").trim() != "0" ? "sudo " : ""

var must = Fn.new {|cmd|
  if (Sh.run(cmd) != 0) Sh.die("polecenie nie powiodło się: " + cmd)
}

// binarka kompilatora wyprodukowana przez `bit build --release`
var findBinary = Fn.new {
  var d = "cache/build/release"
  for (n in ["hsharp", "h#", "cli"]) {
    var p = d + "/" + n
    if (File.exists(p) && Sh.isExecutable(p)) return p
  }
  // awaryjnie: jedyny plik wykonywalny w katalogu wynikowym
  var found = Sh.capture("find " + d + " -maxdepth 2 -type f -perm -u+x ! -name '*.so' ! -name '*.a' ! -name '*.o' ! -name '*.sh' 2>/dev/null | head -n 1").trim()
  return found == "" ? null : found
}

var buildStage = Fn.new {|n, dest|
  System.print("::group::H# stage%(n) — bit install")
  Sh.run("h# --version")
  Sh.rmrf("cache")
  must.call("bit install")
  System.print("::endgroup::")

  System.print("::group::H# stage%(n) — h# check %(Entry)")
  must.call("h# check " + Sh.q(Entry))
  System.print("::endgroup::")

  System.print("::group::H# stage%(n) — bit build --release")
  must.call("bit build --release " + extra.join(" "))
  System.print("::endgroup::")

  var bin = findBinary.call()
  if (bin == null) {
    System.print("::error::bit build zakończony, ale w cache/build/release nie ma binarki kompilatora")
    Sh.run("ls -la cache/build/release")
    Sh.die("brak binarki")
  }
  Sh.mkdirp(Sh.dirname(dest))
  must.call("install -m 0755 " + Sh.q(bin) + " " + Sh.q(dest))
  System.print("stage%(n) -> %(dest) (%(bin))")
  must.call(Sh.q(dest) + " --version")
}

Sh.mkdirp(Sh.dirname(out))
var stage1 = stages >= 2 ? out + ".stage1" : out
buildStage.call(1, stage1)

if (stages >= 2) {
  // stage1 (zbudowany z tych źródeł) zastępuje stage0 na PATH i buduje źródła ponownie
  must.call(sudo + "install -m 0755 " + Sh.q(stage1) + " /usr/local/bin/hsharp")
  must.call(sudo + "ln -sf /usr/local/bin/hsharp /usr/local/bin/h#")
  buildStage.call(2, out)
  var v1 = Sh.capture(Sh.q(stage1) + " --version").trim()
  var v2 = Sh.capture(Sh.q(out) + " --version").trim()
  if (v1 != v2) {
    System.print("::error::stage1 i stage2 raportują różne wersje: '%(v1)' vs '%(v2)'")
    Sh.die("różne wersje")
  }
  Sh.run("rm -f " + Sh.q(stage1))
}
