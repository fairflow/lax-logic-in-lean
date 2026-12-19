#!/usr/bin/env python3
"""Hold the tutorial page of the calculus St to the Lean module that pins it.

    python3 -I scripts/pst-tutorial-pins.py write [PAGE [MODULE [EXERCISES [GUIDE]]]]
    python3 -I scripts/pst-tutorial-pins.py check [PAGE [MODULE [EXERCISES [GUIDE]]]]
    python3 -I scripts/pst-tutorial-pins.py list  [PAGE [MODULE [EXERCISES [GUIDE]]]]

The defaults, from the root of the repository:

    PAGE       LaxLogic/PLL/PST/campaign/tutorial.md
    MODULE     LaxLogic/PLL/PST/TutorialTest.lean
    EXERCISES  Play/PSTExercises.lean
    GUIDE      LaxLogic/PLL/PST/campaign/users-guide.md

PAGE is the tutorial.  GUIDE is a second page, the user's guide, whose
blocks are held in the same way and which has no exercises; `-` in its
place leaves it out.

The script runs no Lean.  It reads text.  What makes a pin true is the build
of MODULE: each pin there is a `#guard_msgs` test, which fails when what Lean
prints is not the pin's doc comment.  What this script adds is that the page
shows that doc comment and nothing else.

A pin, in MODULE:

    -- pin: label
    /--
    info: what Lean prints
    -/
    #guard_msgs in
    <the command or the example that prints it>

The doc comment may hold several messages, separated by lines `---`, each
beginning with its kind (`info:`, `trace:`, `error:`, `warning:`).  The text
of a pin on the page is the doc comment with the word `info:` or `trace:`
taken off each message (`error:` and `warning:` stay), the messages
separated by an empty line.  `label#k` is message `k` alone, counted from 1.

Every indented block of PAGE and of GUIDE (four spaces) stands under a line
that says what it is:

    <!-- lean: label -->   what Lean prints: the text of the pin `label`
    <!-- input -->         Lean as it is typed: every line of the block is a
                           line of MODULE (compared without the indentation)
    <!-- display -->       anything else: a formula or a table in the page's
                           own wording, a shell command.  Not checked.

`write` replaces the block under each `lean:` line by the text of its pin
(and puts one there if there is none).  `check` exits 1, naming what is
wrong, if

  * a block under a `lean:` line differs from its pin, or its label has no
    pin in MODULE;
  * a line of an `input` block is not a line of MODULE;
  * an indented block stands under none of the three lines (so no output of
    Lean can be typed into the page without a pin: every block is accounted
    for), or the page has a fenced block (```), which this script does not
    read;
  * a pin of MODULE is shown on neither page (a note only: exit 0);
  * the exercises differ: the numbers `Exercise N.M` of PAGE, of MODULE and
    of EXERCISES are not the same set, or the first judgment `⟨[…], …⟩`
    after an exercise's number in EXERCISES is not the first one after it in
    MODULE.

`list` prints the labels of the pins and the numbers of the exercises.

Python 3, standard library only.
"""
import re
import sys

PAGE = "LaxLogic/PLL/PST/campaign/tutorial.md"
MODULE = "LaxLogic/PLL/PST/TutorialTest.lean"
EXERCISES = "Play/PSTExercises.lean"
GUIDE = "LaxLogic/PLL/PST/campaign/users-guide.md"

KINDS = ("info:", "trace:", "error:", "warning:")
DROPPED = ("info:", "trace:")
MARK = re.compile(r"^<!-- (lean: (\S+)|input|display) -->\s*$")
PIN = re.compile(r"^-- pin: (\S+)\s*$")
EXERCISE = re.compile(r"Exercise (\d+\.\d+)")
JUDGMENT = re.compile(r"sys\s+(?:true\s+)?(⟨\[[^⟩]*⟩)")


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read().split("\n")


def pins_of(module_lines):
    """label -> list of messages; a message is a list of lines."""
    pins, problems = {}, []
    i = 0
    while i < len(module_lines):
        m = PIN.match(module_lines[i])
        if not m:
            i += 1
            continue
        label = m.group(1)
        j = i + 1
        if j >= len(module_lines) or not module_lines[j].startswith("/--"):
            problems.append(f"pin {label}: no doc comment on the next line of the module")
            i += 1
            continue
        body = []
        first = module_lines[j][3:]
        if first.rstrip().endswith("-/"):
            body.append(first.rstrip()[:-2].strip())
        else:
            if first.strip():
                body.append(first.strip())
            j += 1
            while j < len(module_lines) and module_lines[j].rstrip() != "-/":
                body.append(module_lines[j])
                j += 1
        k = j + 1
        if k >= len(module_lines) or not module_lines[k].startswith("#guard_msgs"):
            problems.append(f"pin {label}: the doc comment is not followed by `#guard_msgs`")
        messages, cur = [], []
        for line in body:
            if line.strip() == "---":
                messages.append(cur)
                cur = []
            else:
                cur.append(line.rstrip())
        messages.append(cur)
        shown = []
        for msg in messages:
            if not msg or not msg[0].startswith(KINDS):
                problems.append(f"pin {label}: a message does not begin with its kind")
                continue
            for kind in DROPPED:
                if msg[0].startswith(kind):
                    rest = msg[0][len(kind):]
                    msg = [rest[1:] if rest.startswith(" ") else rest] + msg[1:]
            while msg and msg[-1] == "":
                msg.pop()
            while msg and msg[0] == "":
                msg.pop(0)
            shown.append(msg)
        if label in pins:
            problems.append(f"pin {label}: two pins of the module have this label")
        pins[label] = shown
        i = j + 1
    return pins, problems


def text_of(pins, label):
    """The lines the page shows for a label, or None."""
    name, _, number = label.partition("#")
    if name not in pins:
        return None
    messages = pins[name]
    if number:
        if not number.isdigit() or not 1 <= int(number) <= len(messages):
            return None
        return list(messages[int(number) - 1])
    out = []
    for n, msg in enumerate(messages):
        if n:
            out.append("")
        out.extend(msg)
    return out


def is_indented(line):
    return line.startswith("    ") and line.strip() != ""


def block_after(lines, i):
    """The indented block that begins at the first non-empty line at or after
    index i: (start, end), end exclusive; (i, i) if that line is not indented."""
    start = i
    while start < len(lines) and lines[start].strip() == "":
        start += 1
    if start >= len(lines) or not is_indented(lines[start]):
        return i, i
    end = start
    last = start
    while end < len(lines) and (is_indented(lines[end]) or lines[end].strip() == ""):
        if is_indented(lines[end]):
            last = end
        end += 1
    return start, last + 1


def scan(page_lines):
    """The marked blocks, and the indented lines that are in none of them."""
    marked, covered = [], set()
    for i, line in enumerate(page_lines):
        m = MARK.match(line)
        if not m:
            continue
        start, end = block_after(page_lines, i + 1)
        kind = "lean" if m.group(2) else m.group(1)
        marked.append((i, kind, m.group(2), start, end))
        covered.update(range(start, end))
    stray = []
    for i, line in enumerate(page_lines):
        if is_indented(line) and i not in covered:
            if not stray or stray[-1][1] != i:
                stray.append([i, i + 1])
            else:
                stray[-1][1] = i + 1
    fences = [i for i, line in enumerate(page_lines) if line.lstrip().startswith("```")]
    return marked, stray, fences


def exercises_of(lines):
    """number -> the first judgment after it, or None."""
    text = "\n".join(lines)
    found = [(m.start(), m.group(1)) for m in EXERCISE.finditer(text)]
    out = {}
    for n, (pos, number) in enumerate(found):
        if number in out:
            continue
        stop = len(text)
        for later_pos, later in found[n + 1:]:
            if later != number:
                stop = later_pos
                break
        j = JUDGMENT.search(text, pos, stop)
        out[number] = " ".join(j.group(1).split()) if j else None
    return out


def main(argv):
    if len(argv) < 2 or argv[1] not in ("write", "check", "list"):
        print(__doc__)
        return 2
    mode = argv[1]
    page = argv[2] if len(argv) > 2 else PAGE
    module = argv[3] if len(argv) > 3 else MODULE
    exercises = argv[4] if len(argv) > 4 else EXERCISES
    guide = argv[5] if len(argv) > 5 else GUIDE

    module_lines = read(module)
    pins, problems = pins_of(module_lines)

    if mode == "list":
        for label, messages in pins.items():
            print(f"{label}  ({len(messages)} message{'s' if len(messages) != 1 else ''})")
        print("exercises of the module: " + ", ".join(sorted(exercises_of(module_lines))))
        return 0

    pages = [page] + ([guide] if guide != "-" else [])

    if mode == "write":
        for name in pages:
            page_lines = read(name)
            marked, _, _ = scan(page_lines)
            written = 0
            for i, kind, label, start, end in sorted(marked, reverse=True):
                if kind != "lean":
                    continue
                text = text_of(pins, label)
                if text is None:
                    problems.append(f"{name}:{i + 1}: lean: {label}: no such pin in {module}")
                    continue
                new = [("    " + l) if l else "" for l in text]
                if start == end:
                    page_lines[i + 1:i + 1] = [""] + new
                else:
                    page_lines[start:end] = new
                written += 1
            with open(name, "w", encoding="utf-8") as f:
                f.write("\n".join(page_lines))
            print(f"{written} blocks written to {name}")
        for p in problems:
            print("PROBLEM: " + p)
        return 1 if problems else 0

    # check
    module_set = {l.strip() for l in module_lines if l.strip()}
    used = set()
    blocks = inputs = 0
    for name in pages:
        page_lines = read(name)
        marked, stray, fences = scan(page_lines)
        blocks += sum(1 for m in marked if m[1] == "lean")
        inputs += sum(1 for m in marked if m[1] == "input")
        for i, kind, label, start, end in marked:
            where = f"{name}:{i + 1}"
            block = [l[4:].rstrip() if l.strip() else "" for l in page_lines[start:end]]
            if kind == "lean":
                used.add(label.partition("#")[0])
                text = text_of(pins, label)
                if text is None:
                    problems.append(f"{where}: lean: {label}: no such pin in {module}")
                elif start == end:
                    problems.append(f"{where}: lean: {label}: no block under the label (run `write`)")
                elif block != text:
                    for n in range(max(len(block), len(text))):
                        a = block[n] if n < len(block) else "<no line>"
                        b = text[n] if n < len(text) else "<no line>"
                        if a != b:
                            problems.append(
                                f"{where}: lean: {label}: the block differs from its pin at its line "
                                f"{n + 1}\n    the page: {a}\n    the pin:  {b}")
                            break
            elif kind == "input":
                if start == end:
                    problems.append(f"{where}: input: no block under the line")
                for n, l in enumerate(block):
                    if l.strip() and l.strip() not in module_set:
                        problems.append(
                            f"{name}:{start + n + 1}: input: not a line of {module}: {l.strip()}")
            elif start == end:
                problems.append(f"{where}: display: no block under the line")
        for a, b in stray:
            problems.append(
                f"{name}:{a + 1}: an indented block of {b - a} line(s) under no "
                f"`<!-- lean: … -->`, `<!-- input -->` or `<!-- display -->`: {page_lines[a].strip()}")
        for i in fences:
            problems.append(f"{name}:{i + 1}: a fenced block; use an indented block under a label")

    page_lines = read(page)
    on_page = set(EXERCISE.findall("\n".join(page_lines)))
    in_module = exercises_of(module_lines)
    in_file = exercises_of(read(exercises))
    for name, numbers in ((module, set(in_module)), (exercises, set(in_file))):
        if numbers != on_page:
            missing = sorted(on_page - numbers)
            extra = sorted(numbers - on_page)
            problems.append(
                f"exercises: {name} and {page} differ"
                + (f"; not in {name}: {', '.join(missing)}" if missing else "")
                + (f"; not in {page}: {', '.join(extra)}" if extra else ""))
    for number in sorted(set(in_module) & set(in_file)):
        if in_module[number] != in_file[number]:
            problems.append(
                f"exercise {number}: the judgment of {exercises} is {in_file[number]}, "
                f"that of {module} is {in_module[number]}")

    unused = sorted(set(pins) - used)
    for p in problems:
        print("FAIL: " + p)
    if unused:
        print("note: pins shown on no page: " + ", ".join(unused))
    if problems:
        print(f"{len(problems)} problem(s): the pages are not held by their pins")
        return 1
    print(f"ok: {len(pages)} page(s), {blocks} blocks of Lean output equal to their pins "
          f"({len(used)} of {len(pins)} pins shown), {inputs} blocks of input found in the "
          f"module, {len(on_page)} exercises in the tutorial, the module and the exercises file")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
