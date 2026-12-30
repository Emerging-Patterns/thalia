"""Several programs on one file: tests/worker.bend's, and Python's own SQLite.

The first argument is the worker, compiled (tests/files.sh). Every part has a
new directory beside it.
"""

import os
import random
import signal
import sqlite3
import subprocess
import sys
import tempfile
import time

worker = os.path.abspath(sys.argv[1])
here = os.path.dirname(worker)
failed = []


def check(says, ok, seen):
    print(("ok      " if ok else "FAILED  ") + says + ": " + str(seen), flush=True)
    if not ok:
        failed.append(says)


def place():
    return tempfile.mkdtemp(prefix="together.", dir=here)


def start(where, *args):
    return subprocess.Popen([worker, *args], cwd=where, stderr=subprocess.PIPE, text=True)


def said(process):
    return process.communicate(timeout=100)[1].splitlines()


def value(where, sql):
    db = sqlite3.connect(where + "/together.db")
    try:
        return db.execute(sql).fetchone()[0]
    finally:
        db.close()


# 1. each reads and then writes: a step that saw another's half would lose counts
where = place()
before = time.time()
several = [start(where, "count", "1000") for _ in range(4)]  # they make the file at once, too
lines = [said(p) for p in several]
numbers = sorted(int(line[2:]) for some in lines for line in some[1:] if line.startswith("n 1"))
refused = [line for some in lines for line in some if "refused" in line or "not open" in line]
took = time.time() - before
check(
    "4 programs count to 1,000 each on a file none had made",
    value(where, "SELECT n FROM counter") == 4000 and not refused,
    f"{value(where, 'SELECT n FROM counter')}, {len(refused)} refused, {took:.1f} s",
)
check(
    "the upgrades ran once",
    value(where, "SELECT count(*) FROM counter") == 1,
    value(where, "SELECT count(*) FROM counter"),
)

# opening a new file at once, again and again
refused = []
for _ in range(25):
    where = place()
    several = [start(where, "count", "1") for _ in range(6)]
    refused += [
        line for p in several for line in said(p) if "refused" in line or "not open" in line
    ]
    refused += [] if value(where, "SELECT n FROM counter") == 6 else ["lost a count"]
check(
    "6 programs make a new file at once, 25 times",
    not refused,
    f"{len(refused)} refused {refused[:1]}",
)

# 2. killed while it makes the file: all of its upgrades are kept, or none
random.seed(1)
kept = []
for _ in range(40):
    where = place()
    p = start(where, "pairs", "1000000")
    time.sleep(random.random() * 0.06)
    p.send_signal(signal.SIGKILL)
    p.communicate()
    kept.append(
        (
            value(where, "SELECT count(*) FROM sqlite_master WHERE type = 'table'"),
            value(where, "PRAGMA user_version"),
        )
    )
check(
    "40 kills with -9 while the file is made",
    set(kept) <= {(0, 0), (2, 2)},
    f"{kept.count((0, 0))} had nothing, {kept.count((2, 2))} had both tables",
)

# killed at any moment after that: what was said to be kept is there, and no half
# of a pair. "open" says that the tables are there to look at
where = place()
lost = halves = steps = midway = opened = 0
for _ in range(60):
    p = start(where, "pairs", "1000000")
    opened += p.stderr.readline() == "open\n"
    time.sleep(0.03 + random.random() * 0.1)
    p.send_signal(signal.SIGKILL)
    lines = [line for line in p.communicate()[1].split("\n")[:-1] if line.startswith("kept")]
    there = (
        value(where, "SELECT coalesce(max(step), -1) FROM pairs")
        if os.path.exists(where + "/together.db")
        else -1
    )
    if lines:
        steps += len(lines)
        lost += there < int(lines[-1].split()[1])
        midway += there > int(lines[-1].split()[1])
    halves += value(
        where, "SELECT count(*) FROM (SELECT step FROM pairs GROUP BY step HAVING count(*) != 2)"
    )
check(
    "60 kills with -9 at any moment",
    opened == 60 and steps > 0 and not lost and not halves and value(where, "PRAGMA integrity_check") == "ok",
    f"{opened} opened, {steps} steps kept, {lost} lost, {halves} half, {midway} kept but not said yet",
)

# killed between the two writes of a step: the first is gone, and the lock too
was = value(where, "SELECT count(*) FROM pairs")
wrote = left = 0
for _ in range(20):
    p = start(where, "gap", "5000")
    wrote += [p.stderr.readline(), p.stderr.readline()] == ["open\n", "wrote one\n"]
    p.send_signal(signal.SIGKILL)
    p.wait()
    left += value(where, "SELECT count(*) FROM pairs") - was
lines = said(start(where, "gap", "0"))
check(
    "20 kills with -9 between two writes",
    wrote == 20
    and not left
    and lines[-1].startswith("kept")
    and value(where, "SELECT count(*) FROM pairs") == was + 2,
    f"{wrote} had written the first, {left} rows left, then {lines[-1]!r}",
)

# 3. another program holds the lock
where = place()
said(start(where, "count", "1"))
other = sqlite3.connect(where + "/together.db", isolation_level=None)
other.execute("BEGIN IMMEDIATE")
other.execute("UPDATE counter SET n = 50")
p = start(where, "count", "1")
time.sleep(0.7)
waits = p.poll() is None
other.execute("COMMIT")
lines = said(p)
check(
    "waits for another program and goes on from what it left",
    waits and lines == ["open", "n 1"] and value(where, "SELECT n FROM counter") == 51,
    f"{lines}, {value(where, 'SELECT n FROM counter')}",
)

# 4. and holds it for longer than the patience
other.execute("BEGIN IMMEDIATE")
before = time.time()
lines = said(start(where, "once", "300"))
took = time.time() - before
other.execute("ROLLBACK")
check(
    "gives up after its patience of 300 ms",
    "busy the database is busy" in lines[-1] and 0.3 <= took < 2 and value(where, "SELECT n FROM counter") == 51,
    f"{lines}, {took:.2f} s",
)

# 5. what a step reads is of one moment, though another writes meanwhile
p = start(where, "read", "600")
p.stderr.readline()
time.sleep(0.3)
other.execute("UPDATE counter SET n = 70")
lines = said(p)
check(
    "a reading step sees one moment, and holds up no writer",
    lines == ["changed by 0"] and value(where, "SELECT n FROM counter") == 70,
    lines,
)

sys.exit(bool(failed))
