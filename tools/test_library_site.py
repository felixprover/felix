#!/usr/bin/env python3
"""Check the publication boundary and overview links without invoking a prover."""

from html.parser import HTMLParser
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest


REPOSITORY = Path(__file__).resolve().parent.parent
overview = runpy.run_path(str(REPOSITORY / "tools/library-site.py"))["overview"]


class Links(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.hrefs = []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            self.hrefs.extend(value for name, value in attrs if name == "href")


class LibrarySiteTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="felix-site-test-")
        self.addCleanup(self.temporary.cleanup)
        self.work = Path(self.temporary.name)
        self.output = self.work / "html"
        for name in ["library/everything.html", "library/everything/declarations.html",
                     "library/set.html", "library/set/product.html",
                     "library/set/product/associator.html", "library/set/a & b.html",
                     "_static/naproche-html.css", "_static/naproche-html.js"]:
            path = self.output / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("", encoding="utf-8")

    def test_hierarchy_links_each_theory_once_including_file_directory_pairs(self):
        navigation, hierarchy, count = overview(self.output)
        self.assertEqual(count, 5)
        self.assertEqual(set(Links(navigation).hrefs), {"#general", "#set"})
        self.assertCountEqual(Links(hierarchy).hrefs, [
            "library/everything", "library/set", "library/set/product",
            "library/set/product/associator", "library/set/a%20%26%20b"])
        self.assertIn("A &amp; b", hierarchy)

    def test_partial_export_is_rejected(self):
        (self.output / "library/everything.html").unlink()
        with self.assertRaisesRegex(ValueError, "first export library/everything.tex"):
            overview(self.output)

    def test_publish_requires_successful_export_before_uploading(self):
        for name in ["Makefile", "tools/verification-command.pl", "tools/library-site.py",
                     "site/index.html", "site/library.css"]:
            target = self.work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPOSITORY / name, target)
        binaries = self.work / "bin"
        binaries.mkdir()
        commands = {
            "stack": '''#!/bin/sh
if [ "$1" = build ]; then exit 0; fi
printf '%s\\n' "$@" > verified-arguments
exit "${FELIX_TEST_FAILURE:-0}"
''',
            "git": '''#!/bin/sh
if [ "$1" = rev-parse ]; then printf '%040d\\n' 1; fi
''',
            "rsync": '''#!/bin/sh
test -s html/index.html || exit 1
printf '%s\\n' "$@" > uploaded-arguments
''',
        }
        for name, command in commands.items():
            path = binaries / name
            path.write_text(command)
            path.chmod(0o755)
        env = {key: value for key, value in os.environ.items()
               if key not in {"MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES", "FELIX_STORE",
                              "FELIX_VERIFY_FLAGS", "FELIX_JOBS", "RSYNC_FLAGS", "DEPLOY_DEST"}}
        env["PATH"] = str(binaries) + os.pathsep + env["PATH"]
        result = subprocess.run(["make", "publish"], cwd=self.work, env=env,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        verified = (self.work / "verified-arguments").read_text().splitlines()
        self.assertIn("library/everything.tex", verified)
        self.assertIn("--html", verified)
        self.assertIn(".cache/publication.sqlite", verified)
        uploaded = self.work / "uploaded-arguments"
        self.assertIn("--chmod=D755,F644", uploaded.read_text().splitlines())
        self.assertIn("vps:/var/www/naproche.org/felix/", uploaded.read_text().splitlines())
        uploaded.unlink()

        # A stale, complete export must not be uploaded after verification fails.
        env["FELIX_TEST_FAILURE"] = "1"
        result = subprocess.run(["make", "publish"], cwd=self.work, env=env,
                                capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(uploaded.exists())

        # An incomplete export must also stop publication.
        env["FELIX_TEST_FAILURE"] = "0"
        (self.output / "library/everything/declarations.html").unlink()
        result = subprocess.run(["make", "publish"], cwd=self.work, env=env,
                                capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(uploaded.exists())


if __name__ == "__main__":
    unittest.main()
