#!/usr/bin/env python3
"""Write src/page.bend from page/page.html: its text, and a policy with the
hashes of its style and its script. `--check` writes nothing and fails when
src/page.bend isn't what would be written."""
import base64
import hashlib
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
WIDTH = 96


def literal(text):
    for plain, written in (("\\", "\\\\"), ('"', '\\"'), ("\n", "\\n")):
        text = text.replace(plain, written)
    return '"' + text + '"'


def lines(text):
    """The text in pieces that bolt's line limit takes, a line or less each."""
    for line in text.splitlines(keepends=True):
        while line:
            size = WIDTH
            while len(literal(line[:size])) > 110:
                size -= 1
            yield "    " + literal(line[:size])
            line = line[size:]


def hashed(page, tag):
    [inner] = re.findall(f"<{tag}>(.*?)</{tag}>", page, re.DOTALL)
    digest = hashlib.sha256(inner.encode("ascii")).digest()
    return "'sha256-" + base64.b64encode(digest).decode() + "'"


def defined(name, says, text):
    return (f"# {says}\ndef {name}() -> List<&2, String>:  # noqa: L001 the page's text\n  [\n"
            + ",\n".join(lines(text)) + "]\n")


def generated():
    page = (HERE / "page.html").read_bytes().decode("ascii")
    before, after = page.split("@ROOT@")
    policy = ["default-src 'none'", "script-src " + hashed(page, "script"),
              "style-src " + hashed(page, "style"), "connect-src 'self'",
              "img-src data:", "base-uri 'none'", "form-action 'none'",
              "frame-ancestors 'none'"]
    return ("# Written by page/generate.py from page/page.html. Not to be edited:\n"
            "# tests/page.sh fails when this file isn't what the page gives.\n"
            "#\n# Trusted, not proved: that the hashes of `policy` are those of the\n"
            "# page's style and script, which the same test holds them to.\n"
            "import Base\n\n"
            "# the Content-Security-Policy of the page\n"
            "def policy() -> String:  # noqa: L001 a constant of the page's\n  String.join([\n"
            + ",\n".join("    " + literal(p) for p in policy)
            + '], "; ")\n\n'
            + defined("before", "the page up to what it says of the API's root",
                      before)
            + "\n" + defined("after", "the page after that", after))


if __name__ == "__main__":
    target = HERE.parent / "src" / "page.bend"
    if sys.argv[1:] == ["--check"]:
        if target.read_text() != generated():
            sys.exit("src/page.bend is not what page/page.html gives: "
                     "run page/generate.py")
    else:
        target.write_text(generated())
