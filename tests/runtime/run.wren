import "io" for File, Directory
import "os" for Process
import "std/shell" for Sh
import "std/util" for Fs, Args, Txt

class Expect {
  // wartość `key=` z linii EXPECT: do spacji albo (gdy zaczyna się od ") do zamykającego "
  static field(line, key) {
    var at = Expect.find_(line, key + "=")
    if (at < 0) return null
    var s = line[at + key.count + 1...line.count]
    if (s.startsWith("\"")) {
      var e = s.indexOf("\"", 1)
      if (e < 0) return s[1...s.count]
      return s[1...e]
    }
    var sp = s.indexOf(" ")
    return sp < 0 ? s : s[0...sp]
  }
  // pozycja `key=` jako osobnego słowa (początek linii lub po spacji)
  static find_(line, needle) {
    var from = 0
    while (true) {
      var i = line.indexOf(needle, from)
      if (i < 0) return -1
      if (i == 0 || line[i - 1] == " ") return i
      from = i + 1
    }
  }
  // odpowiednik printf '%b': \n \t \r \\ \" \xHH
  static unescape(s) {
    var out = ""
    var i = 0
    var b = s.bytes
    var n = b.count
    var buf = []
    while (i < n) {
      var c = b[i]
      if (c == 92 && i + 1 < n) {
        var d = b[i + 1]
        if (d == 110) {
          buf.add(10)
          i = i + 2
        } else if (d == 116) {
          buf.add(9)
          i = i + 2
        } else if (d == 114) {
          buf.add(13)
          i = i + 2
        } else if (d == 92) {
          buf.add(92)
          i = i + 2
        } else if (d == 34) {
          buf.add(34)
          i = i + 2
        } else if (d == 120 && i + 3 < n + 0) {
          buf.add(Expect.hex_(b[i + 2]) * 16 + Expect.hex_(b[i + 3]))
          i = i + 4
        } else {
          buf.add(c)
          i = i + 1
        }
      } else {
        buf.add(c)
        i = i + 1
      }
    }
    return Expect.fromBytes_(buf)
  }
  static hex_(c) {
    if (c >= 48 && c <= 57) return c - 48
    if (c >= 97 && c <= 102) return c - 87
    if (c >= 65 && c <= 70) return c - 55
    return 0
  }
  static fromBytes_(list) {
    var s = ""
    for (b in list) s = s + String.fromByte(b)
    return s
  }
}

var args = Args.list
var H = args.count > 0 ? args[0] : "h#"
var dir = Sh.capture("cd " + Sh.q(Sh.scriptDir) + " && pwd").trim()
var tmp = Sh.mkdtemp("/tmp/hsh-rt-tests-")
var fail = 0
var n = 0
var newCompiler = Sh.env("HSH_TEST_NEW_COMPILER") == "1"

var files = []
for (f in Directory.list(dir + "/cases")) if (f.endsWith(".h#")) files.add(f)
files = Txt.sortBy(files)

var stripAnsi = Fn.new {|t|
  // usuwa sekwencje ESC [ ... m
  var out = ""
  var i = 0
  var b = t.bytes
  var buf = []
  while (i < b.count) {
    if (b[i] == 27 && i + 1 < b.count && b[i + 1] == 91) {
      i = i + 2
      while (i < b.count && b[i] != 109) i = i + 1
      i = i + 1
    } else {
      buf.add(b[i])
      i = i + 1
    }
  }
  return Expect.fromBytes_(buf)
}

for (file in files) {
  var name = file[0...file.count - 3]
  var path = dir + "/cases/" + file
  var exp = null
  for (l in Fs.lines(path)) {
    if (l.startsWith(";; EXPECT")) {
      exp = l
      break
    }
  }
  if (exp == null) {
    System.print("skip %(name): no ;; EXPECT line")
    continue
  }
  if (exp.contains("needs=compiler") && !newCompiler) {
    System.print("skip %(name): needs a compiler built from this tree (set HSH_TEST_NEW_COMPILER=1)")
    continue
  }
  var wantExit = Expect.field(exp, "exit")
  var wantOut = Expect.field(exp, "stdout")
  var wantErr = Expect.field(exp, "stderr")
  var wantEnv = Expect.field(exp, "env")
  n = n + 1
  var bin = tmp + "/" + name
  var buildCmd = Sh.q(H) + " compile " + Sh.q(path) + " -o " + Sh.q(bin) + " >" + Sh.q(bin + ".build") + " 2>&1"
  if (Sh.run(buildCmd) != 0) {
    System.print("FAIL %(name): does not compile")
    var lines = stripAnsi.call(Fs.read(bin + ".build")).trimEnd().split("\n")
    for (i in 0...(lines.count < 5 ? lines.count : 5)) System.print(lines[i])
    fail = fail + 1
    continue
  }
  var runCmd = (wantEnv != null ? "env " + Sh.q(wantEnv) + " " : "") + Sh.q(bin) + " >" + Sh.q(bin + ".out") + " 2>" + Sh.q(bin + ".err")
  var rc = Sh.run(runCmd)
  var ok = true
  if (wantExit != null && rc != Num.fromString(wantExit)) {
    System.print("FAIL %(name): exit %(rc), want %(wantExit)")
    ok = false
  }
  if (wantOut != null) {
    var want = Expect.unescape(wantOut) + "\n"
    var got = Fs.read(bin + ".out")
    if (want != got) {
      System.print("FAIL %(name): stdout differs")
      System.print("  want: " + want.replace("\n", "\\n"))
      System.print("  got:  " + got.replace("\n", "\\n"))
      ok = false
    }
  }
  if (wantErr != null) {
    if (!Fs.read(bin + ".err").contains(wantErr)) {
      System.print("FAIL %(name): stderr lacks \"%(wantErr)\"")
      ok = false
    }
  }
  if (ok) {
    System.print("ok   %(name)")
  } else {
    fail = fail + 1
  }
}
Sh.rmrf(tmp)
System.print("%(n - fail)/%(n) runtime tests passed")
if (fail > 0) Fiber.abort("%(fail) testów nie przeszło")
