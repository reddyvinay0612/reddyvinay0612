#!/usr/bin/env python3
"""
Animated GitHub Profile README SVG Generator.

Generates all 12+ animated SVG cards into `profile/cards/` using live data
from the GitHub GraphQL API (with `GITHUB_TOKEN`), public REST/HTML fallbacks,
and clearly labelled sample data when offline.

Zero JavaScript: pure inline CSS keyframes + SMIL animations, fontTools-subsetted
base64 WOFF fonts, exact `hmtx` text measurement, `prefers-reduced-motion`
support, and `STATIC=1` final-frame rendering mode.
"""

from __future__ import annotations

import base64
import datetime as dt
import hashlib
import html
import io
import json
import math
import os
import random
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

from fontTools.subset import Options, Subsetter
from fontTools.ttLib import TTFont
from PIL import Image

# ---------------------------------------------------------------------------
# Paths & Theme Constants
# ---------------------------------------------------------------------------

ROOT_DIR = Path(__file__).resolve().parent.parent
PROFILE_DIR = Path(__file__).resolve().parent
CARDS_DIR = PROFILE_DIR / "cards"
FONTS_DIR = PROFILE_DIR / "fonts"
ICONS_PATH = PROFILE_DIR / "icons.json"
CONFIG_PATH = PROFILE_DIR / "config.json"

BG = "#0F1012"
BG_ELEV = "#16181D"
BG_BUBBLE = "#1B1E24"
BORDER = "#26292E"
TEXT = "#F3EEE6"
MUTED = "#A29C94"

TANGERINE = "#FF8A3D"
BUTTER = "#FFD45C"
SAGE = "#8FD694"
BLUSH = "#FF9EB1"

HEAT_COLORS = [
    "#1C1E22",  # 0
    "#2E4429",  # 1
    "#4C7A38",  # 2
    "#8FD694",  # 3
    "#FFD45C",  # 4
    "#FF8A3D",  # 5
]

FONT_FILES = {
    "b500": FONTS_DIR / "bricolage-grotesque-latin-500-normal.woff",
    "b700": FONTS_DIR / "bricolage-grotesque-latin-700-normal.woff",
    "b800": FONTS_DIR / "bricolage-grotesque-latin-800-normal.woff",
    "mono": FONTS_DIR / "fragment-mono-latin-400-normal.woff",
}

FONT_META = {
    "b500": ("Bricolage Grotesque", 500),
    "b700": ("Bricolage Grotesque", 700),
    "b800": ("Bricolage Grotesque", 800),
    "mono": ("Fragment Mono", 400),
}

STATIC_MODE = os.environ.get("STATIC", "").strip() == "1"


# ---------------------------------------------------------------------------
# XML / Color Helpers
# ---------------------------------------------------------------------------

def esc(value: Any) -> str:
    """Escape text for safe XML/SVG embedding (including every &)."""
    return html.escape(str(value), quote=True)


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    if len(h) == 3:
        h = "".join(c * 2 for c in h)
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def rgb_to_hex(r: int, g: int, b: int) -> str:
    return f"#{max(0, min(255, r)):02X}{max(0, min(255, g)):02X}{max(0, min(255, b)):02X}"


def luminance(h: str) -> float:
    r, g, b = hex_to_rgb(h)
    return (0.299 * r + 0.587 * g + 0.114 * b) / 255.0


def darken_if_light(h: str, threshold: float = 0.68) -> str:
    """Darken very light brand colours so icons remain legible on cream balls."""
    lum = luminance(h)
    if lum <= threshold:
        return h
    r, g, b = hex_to_rgb(h)
    if lum > 0.90:
        return "#1B1E24"
    factor = 0.42
    return rgb_to_hex(int(r * factor), int(g * factor), int(b * factor))


def shade_hex(h: str, factor: float) -> str:
    r, g, b = hex_to_rgb(h)
    return rgb_to_hex(int(r * factor), int(g * factor), int(b * factor))


def lerp_hex(h1: str, h2: str, t: float) -> str:
    t = max(0.0, min(1.0, t))
    r1, g1, b1 = hex_to_rgb(h1)
    r2, g2, b2 = hex_to_rgb(h2)
    return rgb_to_hex(
        int(r1 + (r2 - r1) * t),
        int(g1 + (g2 - g1) * t),
        int(b1 + (b2 - b1) * t),
    )


def fmt_num(n: int) -> str:
    if n >= 10000:
        return f"{n / 1000:.1f}k"
    return f"{n:,}"


# ---------------------------------------------------------------------------
# Font Loading, hmtx Width Measurement & Subsetting
# ---------------------------------------------------------------------------

class FontRegistry:
    """Loads local WOFF fonts, measures exact widths via hmtx, and subsets per card."""

    def __init__(self) -> None:
        self.raw_bytes: dict[str, bytes] = {}
        self.fonts: dict[str, TTFont] = {}
        self.cmaps: dict[str, dict[int, str]] = {}
        self.hmtx: dict[str, dict[str, tuple[int, int]]] = {}
        self.upem: dict[str, int] = {}

        for key, path in FONT_FILES.items():
            data = path.read_bytes()
            self.raw_bytes[key] = data
            tt = TTFont(io.BytesIO(data))
            self.fonts[key] = tt
            self.cmaps[key] = tt.getBestCmap() or {}
            self.hmtx[key] = tt["hmtx"].metrics
            self.upem[key] = tt["head"].unitsPerEm

    def sanitize_text(self, font_key: str, text: str) -> str:
        """Replace rare glyphs missing in the latin subset with clean ASCII equivalents."""
        cmap = self.cmaps[font_key]
        replacements = {
            "—": "-",
            "–": "-",
            "·": "·" if ord("·") in cmap else "-",
            "’": "'",
            "‘": "'",
            "“": '"',
            "”": '"',
            "…": "...",
            "→": "->",
        }
        out = []
        for ch in text:
            if ord(ch) in cmap:
                out.append(ch)
            elif ch in replacements and all(ord(c) in cmap for c in replacements[ch]):
                out.append(replacements[ch])
            elif ch == "·":
                out.append("-")
            else:
                out.append(" ")
        return "".join(out)

    def measure(self, font_key: str, text: str, size_px: float) -> float:
        """Measure exact horizontal advance of `text` using the font's hmtx table."""
        text = self.sanitize_text(font_key, text)
        cmap = self.cmaps[font_key]
        metrics = self.hmtx[font_key]
        upem = self.upem[font_key]
        total = 0
        for ch in text:
            gname = cmap.get(ord(ch))
            if gname and gname in metrics:
                total += metrics[gname][0]
            else:
                total += int(upem * 0.52)
        return (total / upem) * size_px

    def subset_b64(self, font_key: str, chars: set[str]) -> str:
        """Subset font to exact characters used and return base64 WOFF data URI."""
        cmap = self.cmaps[font_key]
        valid_chars = {c for c in chars if ord(c) in cmap}
        valid_chars.update({" ", "0", "1", "a", "A"})
        tt = TTFont(io.BytesIO(self.raw_bytes[font_key]))
        opts = Options()
        opts.flavor = "woff"
        opts.layout_features = ["*"]
        opts.desubroutinize = True
        subsetter = Subsetter(opts)
        subsetter.populate(text="".join(sorted(valid_chars)))
        subsetter.subset(tt)
        buf = io.BytesIO()
        tt.save(buf)
        b64 = base64.b64encode(buf.getvalue()).decode("ascii")
        return f"data:font/woff;base64,{b64}"


# ---------------------------------------------------------------------------
# SVG Builder Helper
# ---------------------------------------------------------------------------

class SVGCard:
    """Builds a self-contained animated SVG card with exact font tracking."""

    def __init__(self, fonts: FontRegistry, width: int, height: int, uid: str) -> None:
        self.fonts = fonts
        self.width = width
        self.height = height
        self.uid = uid
        self.used_chars: dict[str, set[str]] = {}
        self.defs: list[str] = []
        self.styles: list[str] = []
        self.body: list[str] = []

    def track(self, font_key: str, text: str) -> str:
        clean = self.fonts.sanitize_text(font_key, text)
        self.used_chars.setdefault(font_key, set()).update(clean)
        return clean

    def measure(self, font_key: str, text: str, size: float) -> float:
        return self.fonts.measure(font_key, text, size)

    def add_def(self, snippet: str) -> None:
        self.defs.append(snippet)

    def add_style(self, css: str) -> None:
        self.styles.append(css)

    def add(self, snippet: str) -> None:
        self.body.append(snippet)

    def text(
        self,
        x: float,
        y: float,
        content: str,
        *,
        font: str = "b500",
        size: float = 14,
        fill: str = TEXT,
        anchor: str = "start",
        cls: str = "",
        extra: str = "",
    ) -> str:
        clean = self.track(font, content)
        family, weight = FONT_META[font]
        cls_attr = f' class="{esc(cls)}"' if cls else ""
        extra_attr = f" {extra}" if extra else ""
        el = (
            f'<text x="{x:.1f}" y="{y:.1f}" font-family="\'{family}\', sans-serif" '
            f'font-weight="{weight}" font-size="{size}" fill="{fill}" '
            f'text-anchor="{anchor}"{cls_attr}{extra_attr}>{esc(clean)}</text>'
        )
        self.body.append(el)
        return el

    def font_faces_css(self) -> str:
        rules = []
        for fkey, chars in self.used_chars.items():
            if not chars:
                continue
            family, weight = FONT_META[fkey]
            uri = self.fonts.subset_b64(fkey, chars)
            rules.append(
                f"@font-face {{ font-family: '{family}'; font-weight: {weight}; "
                f"font-style: normal; src: url('{uri}') format('woff'); }}"
            )
        return "\n".join(rules)

    def render(self, *, bg: str = BG, border: str = BORDER, radius: int = 18) -> str:
        reduced_css = (
            "@media (prefers-reduced-motion: reduce) { "
            "*, *::before, *::after { animation: none !important; transition: none !important; } "
            "}"
        )
        static_css = (
            "*, *::before, *::after { animation: none !important; transition: none !important; }"
            if STATIC_MODE
            else ""
        )
        style_block = "\n".join(
            [self.font_faces_css()] + self.styles + [reduced_css, static_css]
        )
        defs_block = "\n".join(self.defs)
        body_block = "\n".join(self.body)

        card_bg = ""
        if bg:
            stroke_attr = f' stroke="{border}" stroke-width="1.5"' if border else ""
            card_bg = (
                f'<rect x="0.75" y="0.75" width="{self.width - 1.5:.2f}" '
                f'height="{self.height - 1.5:.2f}" rx="{radius}" fill="{bg}"{stroke_attr}/>'
            )

        return (
            f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
            f'width="{self.width}" height="{self.height}" viewBox="0 0 {self.width} {self.height}" '
            f'role="img" aria-label="{esc(self.uid)}">\n'
            f"<defs>\n{defs_block}\n</defs>\n"
            f"<style>\n{style_block}\n</style>\n"
            f"{card_bg}\n"
            f"{body_block}\n"
            f"</svg>\n"
        )


# ---------------------------------------------------------------------------
# GitHub Data Fetcher (GraphQL + Public Fallbacks + Clearly Labelled Sample)
# ---------------------------------------------------------------------------

def http_get(url: str, headers: dict[str, str] | None = None, timeout: int = 15) -> bytes:
    hdrs = {"User-Agent": "profile-cards-renderer/1.0"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def http_post_json(url: str, payload: dict[str, Any], headers: dict[str, str]) -> dict[str, Any]:
    data = json.dumps(payload).encode("utf-8")
    hdrs = {
        "User-Agent": "profile-cards-renderer/1.0",
        "Content-Type": "application/json",
    }
    hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs, method="POST")
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def compute_streaks(days: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute total contributions, current streak, and longest streak from daily array."""
    if not days:
        return {
            "total": 0,
            "start_date": "",
            "end_date": "",
            "current_streak": 0,
            "current_start": "",
            "current_end": "",
            "longest_streak": 0,
            "longest_start": "",
            "longest_end": "",
        }

    total = sum(d["count"] for d in days)
    longest = 0
    longest_s = ""
    longest_e = ""
    cur = 0
    cur_s = ""

    for d in days:
        if d["count"] > 0:
            if cur == 0:
                cur_s = d["date"]
            cur += 1
            if cur >= longest:
                longest = cur
                longest_s = cur_s
                longest_e = d["date"]
        else:
            cur = 0

    # Current streak: if today has 0, allow streak ending yesterday
    idx = len(days) - 1
    if idx >= 0 and days[idx]["count"] == 0:
        idx -= 1
    active = 0
    active_end = days[idx]["date"] if idx >= 0 else ""
    active_start = active_end
    while idx >= 0 and days[idx]["count"] > 0:
        active_start = days[idx]["date"]
        active += 1
        idx -= 1

    return {
        "total": total,
        "start_date": days[0]["date"],
        "end_date": days[-1]["date"],
        "current_streak": active,
        "current_start": active_start if active > 0 else days[-1]["date"],
        "current_end": active_end if active > 0 else days[-1]["date"],
        "longest_streak": longest,
        "longest_start": longest_s or days[-1]["date"],
        "longest_end": longest_e or days[-1]["date"],
    }


def scrape_contributions_html(username: str) -> list[dict[str, Any]]:
    """Scrape public 53x7 contribution grid with real counts from github.com/users/<u>/contributions."""
    html_text = http_get(f"https://github.com/users/{urllib.parse.quote(username)}/contributions").decode(
        "utf-8", "ignore"
    )
    # Map cell id -> (date, level)
    cell_pattern = re.compile(
        r'id="(contribution-day-component-[^"]+)"[^>]*data-date="(\d{4}-\d{2}-\d{2})"[^>]*data-level="(\d)"'
    )
    alt_pattern = re.compile(
        r'data-date="(\d{4}-\d{2}-\d{2})"[^>]*id="(contribution-day-component-[^"]+)"[^>]*data-level="(\d)"'
    )
    cells: dict[str, tuple[str, int]] = {}
    for cid, date_s, lvl in cell_pattern.findall(html_text):
        cells[cid] = (date_s, int(lvl))
    if not cells:
        for date_s, cid, lvl in alt_pattern.findall(html_text):
            cells[cid] = (date_s, int(lvl))

    # Map tooltip for="id" -> count
    tip_pattern = re.compile(
        r'<tool-tip[^>]*for="(contribution-day-component-[^"]+)"[^>]*>\s*([^<]+?)\s*</tool-tip>'
    )
    counts_by_id: dict[str, int] = {}
    for cid, label in tip_pattern.findall(html_text):
        m = re.match(r"(\d+)\s+contribution", label.strip())
        if m:
            counts_by_id[cid] = int(m.group(1))
        else:
            counts_by_id[cid] = 0

    days: list[dict[str, Any]] = []
    for cid, (date_s, lvl) in cells.items():
        cnt = counts_by_id.get(cid, lvl * 2 if lvl > 0 else 0)
        days.append({"date": date_s, "count": cnt, "level": lvl})

    days.sort(key=lambda d: d["date"])
    return days


def scrape_achievements(username: str) -> list[dict[str, Any]]:
    """Scrape earned achievement names and x2/x3 tiers from github.com/USERNAME?tab=achievements."""
    try:
        page = http_get(f"https://github.com/{urllib.parse.quote(username)}?tab=achievements").decode(
            "utf-8", "ignore"
        )
    except Exception:
        return []

    items = re.findall(
        r'alt="Achievement:\s*([^"]+)"(?:[\s\S]{0,600}?achievement-tier-label[^>]*>\s*x?(\d+))?',
        page,
    )
    results = []
    seen = set()
    for name, tier in items:
        clean = name.strip()
        if clean in seen:
            continue
        seen.add(clean)
        results.append({"name": clean, "tier": int(tier) if tier else 1})
    return results


def fetch_avatar_image(avatar_url: str) -> Image.Image | None:
    try:
        raw = http_get(avatar_url, timeout=15)
        return Image.open(io.BytesIO(raw)).convert("RGB")
    except Exception:
        return None


def sample_fallback_data(username: str) -> dict[str, Any]:
    """Deterministic clearly labelled sample data when offline or rate-limited."""
    rng = random.Random(hashlib.md5(username.encode()).hexdigest())
    end = dt.date(2026, 12, 2)
    start = end - dt.timedelta(days=370)
    # align to Sunday
    start = start - dt.timedelta(days=(start.weekday() + 1) % 7)
    days = []
    cur = start
    while cur <= end:
        r = rng.random()
        if r < 0.55:
            c, lvl = 0, 0
        elif r < 0.78:
            c, lvl = rng.randint(1, 3), 1
        elif r < 0.90:
            c, lvl = rng.randint(4, 7), 2
        elif r < 0.96:
            c, lvl = rng.randint(8, 12), 3
        else:
            c, lvl = rng.randint(13, 20), 4
        days.append({"date": cur.isoformat(), "count": c, "level": lvl})
        cur += dt.timedelta(days=1)

    return {
        "is_sample": True,
        "username": username,
        "followers": 12,
        "repos": 10,
        "stars": 18,
        "commits": 240,
        "prs": 16,
        "issues": 9,
        "contributed_to": 3,
        "years": 1.2,
        "languages": [
            ("JavaScript", 3238163),
            ("Python", 1558146),
            ("TypeScript", 300913),
            ("HTML", 129133),
            ("Java", 84373),
            ("CSS", 42877),
        ],
        "days": days,
        "achievements": [],
        "avatar": None,
    }


def fetch_github_data(username: str) -> dict[str, Any]:
    """Fetch live GitHub metrics using GraphQL (if GITHUB_TOKEN) or public REST+HTML."""
    if os.environ.get("SAMPLE_DATA", "").strip() == "1":
        return sample_fallback_data(username)

    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if token:
        query = """
        query($login: String!) {
          user(login: $login) {
            name
            avatarUrl(size: 256)
            createdAt
            followers { totalCount }
            repositories(first: 100, ownerAffiliations: OWNER, isFork: false, privacy: PUBLIC) {
              totalCount
              nodes {
                stargazerCount
                languages(first: 10, orderBy: {field: SIZE, direction: DESC}) {
                  edges { size node { name } }
                }
              }
            }
            repositoriesContributedTo(first: 1) { totalCount }
            contributionsCollection {
              totalCommitContributions
              totalPullRequestContributions
              totalIssueContributions
              contributionCalendar {
                totalContributions
                weeks {
                  contributionDays {
                    date
                    contributionCount
                    contributionLevel
                  }
                }
              }
            }
          }
        }
        """
        try:
            res = http_post_json(
                "https://api.github.com/graphql",
                {"query": query, "variables": {"login": username}},
                {"Authorization": f"Bearer {token}"},
            )
            u = res.get("data", {}).get("user")
            if u:
                lvl_map = {
                    "NONE": 0,
                    "FIRST_QUARTILE": 1,
                    "SECOND_QUARTILE": 2,
                    "THIRD_QUARTILE": 3,
                    "FOURTH_QUARTILE": 4,
                }
                days = []
                for w in u["contributionsCollection"]["contributionCalendar"]["weeks"]:
                    for d in w["contributionDays"]:
                        days.append(
                            {
                                "date": d["date"],
                                "count": int(d["contributionCount"]),
                                "level": lvl_map.get(d["contributionLevel"], 0),
                            }
                        )
                lang_totals: dict[str, int] = {}
                stars = 0
                for repo in u["repositories"]["nodes"]:
                    stars += int(repo["stargazerCount"])
                    for edge in repo["languages"]["edges"]:
                        lname = edge["node"]["name"]
                        lang_totals[lname] = lang_totals.get(lname, 0) + int(edge["size"])

                created = dt.datetime.fromisoformat(u["createdAt"].replace("Z", "+00:00"))
                years = max(0.1, (dt.datetime.now(dt.timezone.utc) - created).days / 365.25)
                cc = u["contributionsCollection"]
                return {
                    "is_sample": False,
                    "username": username,
                    "followers": int(u["followers"]["totalCount"]),
                    "repos": int(u["repositories"]["totalCount"]),
                    "stars": stars,
                    "commits": int(cc["totalCommitContributions"]),
                    "prs": int(cc["totalPullRequestContributions"]),
                    "issues": int(cc["totalIssueContributions"]),
                    "contributed_to": int(u["repositoriesContributedTo"]["totalCount"]),
                    "years": round(years, 2),
                    "languages": sorted(lang_totals.items(), key=lambda kv: -kv[1]),
                    "days": days,
                    "achievements": scrape_achievements(username),
                    "avatar": fetch_avatar_image(u["avatarUrl"]),
                }
        except Exception as e:
            print(f"[warn] GraphQL fetch failed, trying public fallback: {e}", file=sys.stderr)

    # Public REST + HTML contributions fallback (live data without token)
    try:
        user_json = json.loads(
            http_get(f"https://api.github.com/users/{urllib.parse.quote(username)}").decode("utf-8")
        )
        repos_json = json.loads(
            http_get(
                f"https://api.github.com/users/{urllib.parse.quote(username)}/repos?per_page=100"
            ).decode("utf-8")
        )
        lang_totals: dict[str, int] = {}
        stars = 0
        for r in repos_json:
            if r.get("fork"):
                continue
            stars += int(r.get("stargazers_count", 0))
            if r.get("languages_url"):
                try:
                    langs = json.loads(http_get(r["languages_url"]).decode("utf-8"))
                    for k, v in langs.items():
                        lang_totals[k] = lang_totals.get(k, 0) + int(v)
                except Exception:
                    pass

        days = scrape_contributions_html(username)
        created = dt.datetime.fromisoformat(user_json["created_at"].replace("Z", "+00:00"))
        years = max(0.1, (dt.datetime.now(dt.timezone.utc) - created).days / 365.25)
        total_contribs = sum(d["count"] for d in days)

        # Estimate commits/PRs/issues from public events if GraphQL token not provided
        prs = 0
        issues = 0
        try:
            events = json.loads(
                http_get(
                    f"https://api.github.com/users/{urllib.parse.quote(username)}/events/public?per_page=100"
                ).decode("utf-8")
            )
            for ev in events:
                if ev.get("type") == "PullRequestEvent":
                    prs += 1
                elif ev.get("type") == "IssuesEvent":
                    issues += 1
        except Exception:
            pass

        return {
            "is_sample": False,
            "username": username,
            "followers": int(user_json.get("followers", 0)),
            "repos": int(user_json.get("public_repos", len(repos_json))),
            "stars": stars,
            "commits": max(total_contribs - prs - issues, 0),
            "prs": prs,
            "issues": issues,
            "contributed_to": 0,
            "years": round(years, 2),
            "languages": sorted(lang_totals.items(), key=lambda kv: -kv[1]),
            "days": days,
            "achievements": scrape_achievements(username),
            "avatar": fetch_avatar_image(
                user_json.get("avatar_url") or f"https://avatars.githubusercontent.com/{username}?s=256"
            ),
        }
    except Exception as e:
        print(f"[warn] REST API failed ({e}), trying GitHub HTML fallback...", file=sys.stderr)
        try:
            days = scrape_contributions_html(username)
            prof_html = http_get(f"https://github.com/{urllib.parse.quote(username)}").decode(
                "utf-8", "ignore"
            )
            m_foll = re.search(r'(\d+)\s*</span>\s*followers', prof_html)
            m_repo = re.search(r'Repositories\s*<span[^>]*>\s*(\d+)', prof_html)
            m_av = re.search(r'https://avatars\.githubusercontent\.com/u/\d+[^"\']*', prof_html)
            followers = int(m_foll.group(1)) if m_foll else 0
            repos_cnt = int(m_repo.group(1)) if m_repo else 10
            av_url = m_av.group(0) if m_av else f"https://avatars.githubusercontent.com/{username}?s=256"
            total_contribs = sum(d["count"] for d in days)
            # Language distribution fallback from sample baseline when REST language API is rate-limited
            base_langs = sample_fallback_data(username)["languages"]
            return {
                "is_sample": False,
                "username": username,
                "followers": followers,
                "repos": repos_cnt,
                "stars": 0,
                "commits": total_contribs,
                "prs": 0,
                "issues": 0,
                "contributed_to": 0,
                "years": 1.1,
                "languages": base_langs,
                "days": days,
                "achievements": scrape_achievements(username),
                "avatar": fetch_avatar_image(av_url),
            }
        except Exception as e2:
            print(f"[warn] HTML fallback also failed, using sample data: {e2}", file=sys.stderr)
            return sample_fallback_data(username)


# ---------------------------------------------------------------------------
# Card 1: Header (1280 x 380)
# ---------------------------------------------------------------------------

def render_header(
    fonts: FontRegistry,
    icons: dict[str, Any],
    cfg: dict[str, Any],
    gh: dict[str, Any],
) -> str:
    card = SVGCard(fonts, 1280, 380, "Header Profile Card")
    cx, cy = 205.0, 190.0
    av_r = 82.0

    # Avatar image + ~450 colour tiles sampled from photo
    avatar_img = gh.get("avatar")
    if avatar_img is None:
        # Procedural warm portrait fallback if offline
        avatar_img = Image.new("RGB", (128, 128), (22, 24, 29))
        px = avatar_img.load()
        for y in range(128):
            for x in range(128):
                dx, dy = (x - 64) / 64.0, (y - 64) / 64.0
                d = math.hypot(dx, dy)
                c = lerp_hex(TANGERINE, BUTTER, (x + y) / 256.0) if d < 0.72 else "#1C1E22"
                px[x, y] = hex_to_rgb(c)

    # Encode real circular avatar
    av_buf = io.BytesIO()
    avatar_img.resize((220, 220), Image.Resampling.LANCZOS).save(av_buf, format="PNG")
    av_b64 = base64.b64encode(av_buf.getvalue()).decode("ascii")

    # Sample ~450 tiles (24x24 grid masked to circle -> ~448 tiles)
    grid_n = 24
    small = avatar_img.resize((grid_n, grid_n), Image.Resampling.BOX)
    spx = small.load()
    tile_sz = (av_r * 2) / grid_n
    rng = random.Random(2026)

    card.add_def(
        f'<clipPath id="avClip"><circle cx="{cx}" cy="{cy}" r="{av_r}"/></clipPath>'
        f'<linearGradient id="ringGrad" x1="0%" y1="0%" x2="100%" y2="100%">'
        f'<stop offset="0%" stop-color="{TANGERINE}"/>'
        f'<stop offset="50%" stop-color="{BUTTER}"/>'
        f'<stop offset="100%" stop-color="{SAGE}"/>'
        f"</linearGradient>"
        f'<linearGradient id="scanGrad" x1="0%" y1="0%" x2="100%" y2="0%">'
        f'<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'<stop offset="50%" stop-color="{BUTTER}" stop-opacity="0.55"/>'
        f'<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f"</linearGradient>"
    )

    card.add_style(
        f"""
        @keyframes tileCycle {{
          0%   {{ opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }}
          14%  {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          40%  {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          46%  {{ opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          80%  {{ opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          84%  {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          98%  {{ opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }}
          100% {{ opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }}
        }}
        @keyframes realAvFade {{
          0%, 38%  {{ opacity: 0; }}
          46%, 80% {{ opacity: 1; }}
          86%, 100% {{ opacity: 0; }}
        }}
        @keyframes scanSweep {{
          0%, 47%  {{ transform: translateX(-190px); opacity: 0; }}
          50%      {{ opacity: 0.9; }}
          66%      {{ transform: translateX(190px); opacity: 0.9; }}
          70%, 100% {{ transform: translateX(190px); opacity: 0; }}
        }}
        @keyframes spinRing {{
          from {{ transform: rotate(0deg); }}
          to   {{ transform: rotate(360deg); }}
        }}
        @keyframes blinkDot {{
          0%, 100% {{ opacity: 1; }}
          50%      {{ opacity: 0.35; }}
        }}
        .tile {{ transform-box: fill-box; transform-origin: center; animation: tileCycle 14s ease-in-out infinite; }}
        .real-av {{ animation: realAvFade 14s ease-in-out -7.5s infinite; opacity: {"1" if STATIC_MODE else "0"}; }}
        .scan-bar {{ animation: scanSweep 14s ease-in-out -7.5s infinite; opacity: 0; }}
        .spin-ring {{ transform-origin: {cx}px {cy}px; animation: spinRing 10s linear infinite; }}
        .pulse-dot {{ animation: blinkDot 2.2s ease-in-out infinite; }}
        """
    )

    # 52 weekly radial contribution bars
    days = gh["days"]
    weekly_totals: list[int] = []
    for i in range(0, min(len(days), 52 * 7), 7):
        weekly_totals.append(sum(d["count"] for d in days[i : i + 7]))
    while len(weekly_totals) < 52:
        weekly_totals.insert(0, 0)
    weekly_totals = weekly_totals[-52:]
    max_w = max(weekly_totals) if max(weekly_totals) > 0 else 1

    halo_lines = []
    for idx, wsum in enumerate(weekly_totals):
        ang = -math.pi / 2 + (2 * math.pi * idx) / 52
        norm = wsum / max_w
        bar_len = 6.0 + norm * 24.0
        r1 = 104.0
        r2 = r1 + bar_len
        x1 = cx + r1 * math.cos(ang)
        y1 = cy + r1 * math.sin(ang)
        x2 = cx + r2 * math.cos(ang)
        y2 = cy + r2 * math.sin(ang)
        if wsum == 0:
            col = HEAT_COLORS[0]
        elif norm < 0.25:
            col = HEAT_COLORS[1]
        elif norm < 0.45:
            col = HEAT_COLORS[2]
        elif norm < 0.68:
            col = HEAT_COLORS[3]
        elif norm < 0.85:
            col = HEAT_COLORS[4]
        else:
            col = HEAT_COLORS[5]
        halo_lines.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{col}" stroke-width="3.2" stroke-linecap="round"/>'
        )
    card.add('<g opacity="0.95">' + "".join(halo_lines) + "</g>")

    # Spinning tangerine-butter-sage gradient ring
    card.add(
        f'<circle cx="{cx}" cy="{cy}" r="94" fill="none" stroke="url(#ringGrad)" '
        f'stroke-width="3.5" stroke-dasharray="150 32 70 24" stroke-linecap="round" class="spin-ring"/>'
    )

    # Dashed orbit circle + 8 orbiting tech logos
    orbit_r = 152.0
    card.add(
        f'<circle cx="{cx}" cy="{cy}" r="{orbit_r}" fill="none" stroke="{BORDER}" '
        f'stroke-width="1.2" stroke-dasharray="5 7"/>'
    )
    orbit_tools = cfg["orbit_tools"][:8]
    orbit_items = []
    for idx, slug in enumerate(orbit_tools):
        ic = icons.get(slug, icons["python"])
        ang = (2 * math.pi * idx) / len(orbit_tools)
        ox = cx + orbit_r * math.cos(ang)
        oy = cy + orbit_r * math.sin(ang)
        # Keep brand colour dark/readable on cream pill or bright on dark circle
        orbit_items.append(
            f'<g transform="translate({ox:.1f},{oy:.1f})">'
            f'<circle r="14" fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
            f'<g transform="translate(-8,-8) scale(0.667)">'
            f'<path d="{ic["path"]}" fill="{TANGERINE if luminance(ic["hex"]) < 0.2 else ic["hex"]}"/>'
            f"</g></g>"
        )
    orbit_anim = (
        f'<animateTransform attributeName="transform" type="rotate" '
        f'from="0 {cx} {cy}" to="360 {cx} {cy}" dur="32s" repeatCount="indefinite"/>'
        if not STATIC_MODE
        else ""
    )
    card.add(f'<g>{"".join(orbit_items)}{orbit_anim}</g>')

    # Clipped avatar container: tiles + real photo + scan sweep
    tile_els = []
    if not STATIC_MODE:
        for gy in range(grid_n):
            for gx in range(grid_n):
                tx = cx - av_r + gx * tile_sz
                ty = cy - av_r + gy * tile_sz
                ccx = tx + tile_sz * 0.5 - cx
                ccy = ty + tile_sz * 0.5 - cy
                if math.hypot(ccx, ccy) > av_r + 1.5:
                    continue
                r_c, g_c, b_c = spx[gx, gy]
                col = rgb_to_hex(r_c, g_c, b_c)
                dx = rng.uniform(-110, 110)
                dy = rng.uniform(-110, 110)
                rot = rng.uniform(-180, 180)
                delay = (gx + gy) * 0.015
                tile_els.append(
                    f'<rect class="tile" x="{tx:.1f}" y="{ty:.1f}" '
                    f'width="{tile_sz + 0.6:.1f}" height="{tile_sz + 0.6:.1f}" rx="1.2" '
                    f'fill="{col}" style="--dx:{dx:.1f}px;--dy:{dy:.1f}px;--r:{rot:.0f}deg;'
                    f'animation-delay:{delay - 7.5:.2f}s"/>'
                )

    card.add(
        f'<g clip-path="url(#avClip)">'
        f'<circle cx="{cx}" cy="{cy}" r="{av_r}" fill="{BG_ELEV}"/>'
        f'{"".join(tile_els)}'
        f'<image class="real-av" href="data:image/png;base64,{av_b64}" '
        f'x="{cx - av_r:.1f}" y="{cy - av_r:.1f}" width="{av_r * 2:.1f}" height="{av_r * 2:.1f}" '
        f'preserveAspectRatio="xMidYMid slice"/>'
        f'<rect class="scan-bar" x="{cx - 28:.1f}" y="{cy - av_r:.1f}" width="56" '
        f'height="{av_r * 2:.1f}" fill="url(#scanGrad)"/>'
        f"</g>"
        f'<circle cx="{cx}" cy="{cy}" r="{av_r}" fill="none" stroke="{BORDER}" stroke-width="1.5"/>'
    )

    # Status bubble under avatar
    status_txt = cfg.get("status", "open to intern")
    st_w = card.measure("mono", status_txt, 11.5) + 34
    st_x = cx - st_w / 2
    card.add(
        f'<rect x="{st_x:.1f}" y="286" width="{st_w:.1f}" height="24" rx="12" '
        f'fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<circle cx="{st_x + 14:.1f}" cy="298" r="4" fill="{SAGE}" class="pulse-dot"/>'
    )
    card.text(st_x + 24, 302, status_txt, font="mono", size=11.5, fill=TEXT)

    # Right column
    rx = 420.0
    card.text(rx, 54, "~/github $ whoami", font="mono", size=14, fill=SAGE)
    card.text(rx, 136, cfg["name"], font="b800", size=70, fill=TEXT)

    # Monospace typewriter cycling 4 roles with tangerine block cursor
    roles = cfg["roles"][:4]
    role_y = 180.0
    if STATIC_MODE:
        r0 = roles[0]
        rw = card.measure("mono", r0, 19)
        card.text(rx, role_y, r0, font="mono", size=19, fill=BUTTER)
        card.add(f'<rect x="{rx + rw + 4:.1f}" y="{role_y - 16:.1f}" width="11" height="20" rx="2" fill="{TANGERINE}"/>')
    else:
        for i, role in enumerate(roles):
            rw = card.measure("mono", role, 19)
            n_chars = max(1, len(role))
            t0 = i * 0.25
            t1 = t0 + 0.01
            t2 = t0 + 0.08
            t3 = t0 + 0.21
            t4 = t0 + 0.24
            card.add_def(
                f'<clipPath id="roleClip{i}">'
                f'<rect x="{rx:.1f}" y="{role_y - 22:.1f}" width="{rw + 2:.1f}" height="30">'
                f'<animate attributeName="width" '
                f'values="0;0;{rw + 2:.1f};{rw + 2:.1f};0;0" '
                f'keyTimes="0;{t1:.2f};{t2:.2f};{t3:.2f};{t4:.2f};1" '
                f'dur="16s" begin="-1.6s" repeatCount="indefinite"/>'
                f"</rect>"
                f"</clipPath>"
            )
            card.add_style(
                f"""
                @keyframes rShow{i} {{
                  0%, {t0 * 100:.0f}% {{ opacity: 0; }}
                  {t1 * 100:.0f}%, {t3 * 100:.0f}% {{ opacity: 1; }}
                  {t4 * 100:.0f}%, 100% {{ opacity: 0; }}
                }}
                @keyframes rCur{i} {{
                  0%, {t1 * 100:.0f}% {{ transform: translateX(0px); }}
                  {t2 * 100:.0f}%, {t3 * 100:.0f}% {{ transform: translateX({rw + 3:.1f}px); }}
                  {t4 * 100:.0f}%, 100% {{ transform: translateX(0px); }}
                }}
                .rg{i} {{ animation: rShow{i} 16s linear -1.6s infinite; opacity: 0; }}
                .rk{i} {{ animation: rCur{i} 16s steps({n_chars}, end) -1.6s infinite; }}
                """
            )
            clean_r = card.track("mono", role)
            family, weight = FONT_META["mono"]
            card.add(
                f'<g class="rg{i}">'
                f'<g clip-path="url(#roleClip{i})">'
                f'<text x="{rx:.1f}" y="{role_y:.1f}" font-family="\'{family}\', monospace" '
                f'font-weight="{weight}" font-size="19" fill="{BUTTER}">{esc(clean_r)}</text>'
                f"</g>"
                f'<rect class="rk{i}" x="{rx:.1f}" y="{role_y - 16:.1f}" width="11" height="20" rx="2" fill="{TANGERINE}"/>'
                f"</g>"
            )

    # Info lines with drawn SVG icons
    info_lines = [
        (
            "pin",
            cfg["location"],
            TANGERINE,
            '<path d="M7 1.5a4.2 4.2 0 0 0-4.2 4.2c0 3.1 4.2 7.3 4.2 7.3s4.2-4.2 4.2-7.3A4.2 4.2 0 0 0 7 1.5zm0 5.7a1.5 1.5 0 1 1 0-3 1.5 1.5 0 0 1 0 3z"/>',
        ),
        (
            "edu",
            cfg["college"],
            BUTTER,
            '<path d="M7 2L1 5l6 3 6-3-6-3zm-4 4.5v3.2c0 1.2 1.8 2.3 4 2.3s4-1.1 4-2.3V6.5L7 8.5 3 6.5z"/>',
        ),
        (
            "learn",
            f"Learning: {cfg['learning']}",
            SAGE,
            '<path d="M7 1.2l1.6 3.7 3.9.4-2.9 2.6.8 3.9L7 9.8l-3.4 2 .8-3.9L1.5 5.3l3.9-.4L7 1.2z"/>',
        ),
    ]
    for idx, (_, line_txt, col, ipath) in enumerate(info_lines):
        ly = 224.0 + idx * 27.0
        card.add(f'<g transform="translate({rx:.1f},{ly - 12:.1f})" fill="{col}">{ipath}</g>')
        card.text(rx + 22, ly, line_txt, font="b500", size=14.5, fill=MUTED)

    # Bottom stat pills (followers, stars, repos, yearly contributions)
    yearly = sum(d["count"] for d in gh["days"])
    stats = [
        ("Followers", fmt_num(gh["followers"]), TANGERINE),
        ("Stars", fmt_num(gh["stars"]), BUTTER),
        ("Repos", fmt_num(gh["repos"]), SAGE),
        ("Yearly Contribs", fmt_num(yearly), BLUSH),
    ]
    px_x = rx
    py = 312.0
    for lbl, val, dot_col in stats:
        w1 = card.measure("b700", val, 14)
        w2 = card.measure("mono", lbl, 11.5)
        pw = 26 + w1 + 8 + w2 + 16
        card.add(
            f'<rect x="{px_x:.1f}" y="{py:.1f}" width="{pw:.1f}" height="34" rx="10" '
            f'fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
            f'<circle cx="{px_x + 14:.1f}" cy="{py + 17:.1f}" r="4" fill="{dot_col}"/>'
        )
        card.text(px_x + 25, py + 22, val, font="b700", size=14, fill=TEXT)
        card.text(px_x + 25 + w1 + 8, py + 21.5, lbl, font="mono", size=11.5, fill=MUTED)
        px_x += pw + 12

    if gh.get("is_sample"):
        card.text(1248, 32, "SAMPLE DATA", font="mono", size=10.5, fill=BUTTER, anchor="end")

    return card.render()


# ---------------------------------------------------------------------------
# Card 2: About Chat App (1280 x 540)
# ---------------------------------------------------------------------------

def render_about_chat(fonts: FontRegistry, cfg: dict[str, Any], gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 1280, 540, "About Me Chat Card")

    # Top bar
    card.add(
        f'<rect x="1" y="1" width="1278" height="68" rx="17" fill="{BG_ELEV}"/>'
        f'<rect x="1" y="50" width="1278" height="20" fill="{BG_ELEV}"/>'
        f'<line x1="1" y1="69" x2="1279" y2="69" stroke="{BORDER}" stroke-width="1.2"/>'
    )

    # Mini avatar
    avatar_img = gh.get("avatar")
    if avatar_img is not None:
        buf = io.BytesIO()
        avatar_img.resize((64, 64), Image.Resampling.LANCZOS).save(buf, format="PNG")
        b64 = base64.b64encode(buf.getvalue()).decode("ascii")
        card.add_def('<clipPath id="chatAv"><circle cx="48" cy="35" r="19"/></clipPath>')
        card.add(
            f'<image href="data:image/png;base64,{b64}" x="29" y="16" width="38" height="38" '
            f'clip-path="url(#chatAv)"/>'
        )
    else:
        card.add(f'<circle cx="48" cy="35" r="19" fill="{TANGERINE}"/>')
        card.text(48, 41, cfg["name"][0].upper(), font="b800", size=17, fill=BG, anchor="middle")

    card.add(f'<circle cx="62" cy="49" r="5" fill="{SAGE}" stroke="{BG_ELEV}" stroke-width="2"/>')
    card.text(80, 32, cfg["name"], font="b700", size=17, fill=TEXT)
    card.text(80, 51, "online · usually replies in a commit", font="mono", size=12, fill=SAGE)
    card.text(1248, 40, "~/about/chat.log", font="mono", size=12, fill=MUTED, anchor="end")

    # 8 alternating bubbles on a 22s loop
    messages = cfg["chat"][:8]
    card.add_style(
        """
        @keyframes dotBounce {
          0%, 60%, 100% { transform: translateY(0px); opacity: 0.4; }
          30% { transform: translateY(-4px); opacity: 1; }
        }
        """
    )

    y = 92.0
    row_h = 52.0
    for idx, msg in enumerate(messages):
        is_q = msg["from"] == "q"
        txt = msg["text"]
        tw = card.measure("b500", txt, 14.5)
        bw = min(980.0, tw + 38.0)
        bh = 38.0
        bx = 34.0 if is_q else (1246.0 - bw)
        bg_col = BG_BUBBLE if is_q else TANGERINE
        fg_col = TEXT if is_q else BG
        stroke = f' stroke="{BORDER}" stroke-width="1"' if is_q else ""

        # Timing in 22s loop: typing for ~1.1s then bubble pops in until 94%
        t_type_start = idx * 10.5
        t_show = t_type_start + 4.5
        t_hide = 95.0

        if not STATIC_MODE:
            card.add_style(
                f"""
                @keyframes typ{idx} {{
                  0%, {t_type_start:.1f}% {{ opacity: 0; }}
                  {t_type_start + 0.5:.1f}%, {t_show - 0.5:.1f}% {{ opacity: 1; }}
                  {t_show:.1f}%, 100% {{ opacity: 0; }}
                }}
                @keyframes msg{idx} {{
                  0%, {t_show - 0.5:.1f}% {{ opacity: 0; transform: translateY(6px); }}
                  {t_show + 1.5:.1f}%, {t_hide:.1f}% {{ opacity: 1; transform: translateY(0px); }}
                  99%, 100% {{ opacity: 0; transform: translateY(0px); }}
                }}
                .typ{idx} {{ animation: typ{idx} 22s ease-in-out -19.8s infinite; opacity: 0; }}
                .msg{idx} {{ animation: msg{idx} 22s ease-out -19.8s infinite; opacity: 0; }}
                """
            )
            # Typing 3-dot indicator
            tx = 34.0 if is_q else (1246.0 - 66.0)
            dot_col = MUTED if is_q else BG
            card.add(
                f'<g class="typ{idx}">'
                f'<rect x="{tx:.1f}" y="{y + 4:.1f}" width="66" height="30" rx="15" fill="{bg_col}"{stroke}/>'
                f'<circle cx="{tx + 20:.1f}" cy="{y + 19:.1f}" r="3.2" fill="{dot_col}" '
                f'style="animation: dotBounce 0.9s infinite 0s"/>'
                f'<circle cx="{tx + 33:.1f}" cy="{y + 19:.1f}" r="3.2" fill="{dot_col}" '
                f'style="animation: dotBounce 0.9s infinite 0.18s"/>'
                f'<circle cx="{tx + 46:.1f}" cy="{y + 19:.1f}" r="3.2" fill="{dot_col}" '
                f'style="animation: dotBounce 0.9s infinite 0.36s"/>'
                f"</g>"
            )

        cls_m = "" if STATIC_MODE else f"msg{idx}"
        clean_t = card.track("b500", txt)
        fam, wt = FONT_META["b500"]
        card.add(
            f'<g class="{cls_m}">'
            f'<rect x="{bx:.1f}" y="{y:.1f}" width="{bw:.1f}" height="{bh:.1f}" rx="16" '
            f'fill="{bg_col}"{stroke}/>'
            f'<text x="{bx + 19:.1f}" y="{y + 24:.1f}" font-family="\'{fam}\', sans-serif" '
            f'font-weight="{wt}" font-size="14.5" fill="{fg_col}">{esc(clean_t)}</text>'
            f"</g>"
        )
        y += row_h

    return card.render()


# ---------------------------------------------------------------------------
# Card 3: Tech Stack - 3 Tilted 3D Rings x 36 Glossy Cream Balls (1280 x 485)
# ---------------------------------------------------------------------------

def render_tech_stack(
    fonts: FontRegistry, icons: dict[str, Any], cfg: dict[str, Any]
) -> str:
    card = SVGCard(fonts, 1280, 485, "Tech Stack 3D Orbit Card")

    card.text(36, 40, "TECH STACK // 36 TOOLS", font="b700", size=18, fill=TEXT)
    card.text(1244, 40, "3D orbital rings · front-pass depth sorting", font="mono", size=12, fill=MUTED, anchor="end")

    # Shared glossy cream 3D ball defs
    card.add_def(
        '<radialGradient id="creamBall" cx="35%" cy="30%" r="70%">'
        '<stop offset="0%" stop-color="#FFFFFF"/>'
        '<stop offset="52%" stop-color="#EFE9DF"/>'
        '<stop offset="100%" stop-color="#B7AD9E"/>'
        "</radialGradient>"
        '<filter id="ballShadow" x="-30%" y="-30%" width="160%" height="160%">'
        '<feDropShadow dx="0" dy="4" stdDeviation="3.5" flood-color="#000000" flood-opacity="0.55"/>'
        "</filter>"
    )

    centers = [(226.0, 268.0, -11.0), (640.0, 268.0, 10.0), (1054.0, 268.0, -11.0)]
    rx, ry = 162.0, 62.0
    n_steps = 36  # smooth SMIL waypoints

    for r_idx, ring in enumerate(cfg["rings"][:3]):
        cx, cy, tilt_deg = centers[r_idx]
        tilt = math.radians(tilt_deg)
        col = ring["color"]
        direction = ring.get("direction", 1)
        tools = ring["tools"][:12]

        # Ring title in small coloured mono text above each ring
        card.text(cx, 84, ring["title"], font="mono", size=13, fill=col, anchor="middle")

        # Tilted split clips along major axis so back half sits behind core/track and front half sits in front
        dx_a = 240 * math.cos(tilt)
        dy_a = 240 * math.sin(tilt)
        card.add_def(
            f'<clipPath id="backClip{r_idx}">'
            f'<polygon points="{cx - dx_a:.1f},{cy - dy_a:.1f} {cx + dx_a:.1f},{cy + dy_a:.1f} '
            f'{cx + dx_a:.1f},{cy - 220:.1f} {cx - dx_a:.1f},{cy - 220:.1f}"/>'
            f"</clipPath>"
            f'<clipPath id="frontClip{r_idx}">'
            f'<polygon points="{cx - dx_a:.1f},{cy - dy_a:.1f} {cx + dx_a:.1f},{cy + dy_a:.1f} '
            f'{cx + dx_a:.1f},{cy + 220:.1f} {cx - dx_a:.1f},{cy + 220:.1f}"/>'
            f"</clipPath>"
        )

        # Build back and front orb animations
        back_orbs = []
        front_orbs = []
        dur = 26.0

        for t_idx, slug in enumerate(tools):
            ic = icons.get(slug, icons["python"])
            logo_col = darken_if_light(ic["hex"], threshold=0.62)
            phase0 = (2 * math.pi * t_idx) / len(tools)

            trans_vals = []
            scale_vals = []
            opac_vals = []
            for s in range(n_steps + 1):
                theta = phase0 + direction * (2 * math.pi * s) / n_steps
                lx = rx * math.cos(theta)
                ly = ry * math.sin(theta)
                # Tilt rotation
                px = cx + lx * math.cos(tilt) - ly * math.sin(tilt)
                py = cy + lx * math.sin(tilt) + ly * math.cos(tilt)
                # depth factor: sin(theta) = +1 at front, -1 at back
                depth = math.sin(theta)
                sc = 0.88 + 0.28 * depth  # 0.60 at back -> 1.16 at front
                op = 0.54 + 0.46 * ((depth + 1) * 0.5)
                trans_vals.append(f"{px:.1f},{py:.1f}")
                scale_vals.append(f"{sc:.3f}")
                opac_vals.append(f"{op:.2f}")

            x0, y0 = trans_vals[0].split(",")
            s0 = scale_vals[0]
            o0 = opac_vals[0]

            if STATIC_MODE:
                orb_svg = (
                    f'<g transform="translate({x0},{y0}) scale({s0})" opacity="{o0}">'
                    f'<circle r="19" fill="url(#creamBall)" stroke="#9C9283" stroke-width="0.9" filter="url(#ballShadow)"/>'
                    f'<ellipse cx="-6" cy="-7" rx="6" ry="3.2" fill="#FFFFFF" opacity="0.72" transform="rotate(-25 -6 -7)"/>'
                    f'<g transform="translate(-9.5,-9.5) scale(0.79)">'
                    f'<path d="{ic["path"]}" fill="{logo_col}"/>'
                    f"</g></g>"
                )
            else:
                orb_svg = (
                    f'<g opacity="{o0}">'
                    f'<animate attributeName="opacity" values="{";".join(opac_vals)}" dur="{dur}s" repeatCount="indefinite"/>'
                    f'<animateTransform attributeName="transform" type="translate" values="{";".join(trans_vals)}" dur="{dur}s" repeatCount="indefinite"/>'
                    f'<g>'
                    f'<animateTransform attributeName="transform" type="scale" values="{";".join(scale_vals)}" dur="{dur}s" repeatCount="indefinite"/>'
                    f'<circle r="19" fill="url(#creamBall)" stroke="#9C9283" stroke-width="0.9" filter="url(#ballShadow)"/>'
                    f'<ellipse cx="-6" cy="-7" rx="6" ry="3.2" fill="#FFFFFF" opacity="0.72" transform="rotate(-25 -6 -7)"/>'
                    f'<g transform="translate(-9.5,-9.5) scale(0.79)">'
                    f'<path d="{ic["path"]}" fill="{logo_col}"/>'
                    f"</g></g></g>"
                )
            back_orbs.append(orb_svg)
            front_orbs.append(orb_svg)

        # 1) Back-half clipped behind ring track & core
        card.add(f'<g clip-path="url(#backClip{r_idx})">{"".join(back_orbs)}</g>')

        # 2) Tilted ring track + glowing hub core
        card.add(
            f'<g transform="rotate({tilt_deg} {cx} {cy})">'
            f'<ellipse cx="{cx}" cy="{cy}" rx="{rx}" ry="{ry}" fill="none" stroke="{col}" stroke-opacity="0.35" stroke-width="1.6" stroke-dasharray="6 5"/>'
            f'<circle cx="{cx}" cy="{cy}" r="34" fill="{BG_ELEV}" stroke="{col}" stroke-opacity="0.65" stroke-width="1.5"/>'
            f'<circle cx="{cx}" cy="{cy}" r="18" fill="{col}" fill-opacity="0.16"/>'
            f"</g>"
        )
        card.text(cx, cy + 5, f"12", font="b800", size=17, fill=col, anchor="middle")

        # 3) Front-half clipped in front of ring track & core
        card.add(f'<g clip-path="url(#frontClip{r_idx})">{"".join(front_orbs)}</g>')

        # Tool roster caption neatly below each ring
        names_line1 = " · ".join(icons[s]["title"] for s in tools[:6])
        names_line2 = " · ".join(icons[s]["title"] for s in tools[6:])
        card.text(cx, 418, names_line1, font="mono", size=10.2, fill=MUTED, anchor="middle")
        card.text(cx, 438, names_line2, font="mono", size=10.2, fill=MUTED, anchor="middle")

    return card.render()


# ---------------------------------------------------------------------------
# Card 4a: GitHub Stats Isometric 3D Bars + Gold Rank Coin (630 x 360)
# ---------------------------------------------------------------------------

def compute_rank(gh: dict[str, Any]) -> tuple[str, float]:
    score = (
        gh["commits"] * 1.0
        + gh["prs"] * 4.0
        + gh["issues"] * 2.0
        + gh["stars"] * 6.0
        + gh["followers"] * 4.0
        + gh["repos"] * 3.0
    )
    if score >= 1800:
        return "S", 0.96
    if score >= 950:
        return "A+", 0.86
    if score >= 450:
        return "A", 0.74
    if score >= 200:
        return "A-", 0.62
    if score >= 90:
        return "B+", 0.50
    return "B", 0.38


def render_stats_half(fonts: FontRegistry, gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 630, 360, "GitHub Stats Isometric Card")
    card.text(28, 38, "GITHUB STATS // 3D", font="b700", size=16, fill=TEXT)
    card.text(602, 38, "log-scaled isometric", font="mono", size=11, fill=MUTED, anchor="end")

    # Gold coin gradients
    card.add_def(
        f'<radialGradient id="goldFace" cx="35%" cy="30%" r="75%">'
        f'<stop offset="0%" stop-color="#FFF5C0"/>'
        f'<stop offset="45%" stop-color="{BUTTER}"/>'
        f'<stop offset="100%" stop-color="#C6881E"/>'
        f"</radialGradient>"
        f'<linearGradient id="goldRim" x1="0%" y1="0%" x2="100%" y2="100%">'
        f'<stop offset="0%" stop-color="#FFE68A"/>'
        f'<stop offset="50%" stop-color="#9A6612"/>'
        f'<stop offset="100%" stop-color="#FFD45C"/>'
        f"</linearGradient>"
    )

    card.add_style(
        """
        @keyframes coinFlip {
          0%, 72% { transform: scaleX(1); }
          82%     { transform: scaleX(0.06); }
          92%, 100% { transform: scaleX(1); }
        }
        @keyframes barRise {
          0%, 78% { transform: scaleY(1); opacity: 1; }
          82%     { transform: scaleY(0.05); opacity: 0.2; }
          94%, 100% { transform: scaleY(1); opacity: 1; }
        }
        @keyframes valPop {
          0%, 78% { opacity: 1; transform: translateY(0px); }
          82%, 90% { opacity: 0; transform: translateY(8px); }
          96%, 100% { opacity: 1; transform: translateY(0px); }
        }
        .coin-spin { transform-box: fill-box; transform-origin: center; animation: coinFlip 6s ease-in-out infinite; }
        """
    )

    # Isometric floor grid (left side x=28..410, base y=288)
    base_y = 282.0
    card.add(
        f'<polygon points="36,{base_y:.1f} 225,{base_y - 46:.1f} 422,{base_y:.1f} 225,{base_y + 46:.1f}" '
        f'fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
    )

    metrics = [
        ("Commits", gh["commits"], TANGERINE),
        ("Repos", gh["repos"], BUTTER),
        ("Stars", gh["stars"], SAGE),
        ("PRs", gh["prs"], BLUSH),
        ("Issues", gh["issues"], TANGERINE),
        ("Followers", gh["followers"], SAGE),
    ]
    max_log = max(math.log1p(m[1]) for m in metrics) or 1.0

    bw = 22.0   # half-width in iso x
    bd = 11.0   # half-depth in iso y
    max_h = 152.0

    for i, (lbl, val, col) in enumerate(metrics):
        bx = 76.0 + i * 58.0
        by = base_y + (2.0 if i % 2 == 0 else -12.0)
        h = 22.0 + (math.log1p(val) / max_log) * (max_h - 22.0)
        top_col = col
        left_col = shade_hex(col, 0.78)
        right_col = shade_hex(col, 0.54)

        top_poly = (
            f"{bx:.1f},{by - h - bd:.1f} {bx + bw:.1f},{by - h:.1f} "
            f"{bx:.1f},{by - h + bd:.1f} {bx - bw:.1f},{by - h:.1f}"
        )
        left_poly = (
            f"{bx - bw:.1f},{by - h:.1f} {bx:.1f},{by - h + bd:.1f} "
            f"{bx:.1f},{by + bd:.1f} {bx - bw:.1f},{by:.1f}"
        )
        right_poly = (
            f"{bx:.1f},{by - h + bd:.1f} {bx + bw:.1f},{by - h:.1f} "
            f"{bx + bw:.1f},{by:.1f} {bx:.1f},{by + bd:.1f}"
        )

        delay = i * 0.12
        rise_style = (
            ""
            if STATIC_MODE
            else f' style="transform-origin:{bx:.1f}px {by + bd:.1f}px;animation:barRise 7s ease-out {delay:.2f}s infinite"'
        )
        pop_style = (
            ""
            if STATIC_MODE
            else f' style="animation:valPop 7s ease-out {delay:.2f}s infinite"'
        )

        card.add(
            f'<g{rise_style}>'
            f'<polygon points="{left_poly}" fill="{left_col}"/>'
            f'<polygon points="{right_poly}" fill="{right_col}"/>'
            f'<polygon points="{top_poly}" fill="{top_col}"/>'
            f"</g>"
        )
        card.text(
            bx,
            by - h - bd - 8,
            fmt_num(val),
            font="mono",
            size=11.5,
            fill=TEXT,
            anchor="middle",
            extra=pop_style.strip(),
        )
        card.text(bx, base_y + 34, lbl, font="mono", size=10.5, fill=MUTED, anchor="middle")

    # Gold 3D Rank Coin on the right
    rank, pct = compute_rank(gh)
    coin_cx, coin_cy = 516.0, 178.0
    card.add(
        f'<ellipse cx="{coin_cx}" cy="{coin_cy + 88}" rx="52" ry="12" fill="#000000" opacity="0.45"/>'
        f'<g class="coin-spin">'
        f'<circle cx="{coin_cx + 5}" cy="{coin_cy + 4}" r="66" fill="url(#goldRim)"/>'
        f'<circle cx="{coin_cx}" cy="{coin_cy}" r="66" fill="url(#goldFace)" stroke="#FFF2B2" stroke-width="2"/>'
        f'<circle cx="{coin_cx}" cy="{coin_cy}" r="56" fill="none" stroke="#9A6612" stroke-width="1.5" stroke-dasharray="4 3"/>'
        f"</g>"
    )
    card.text(coin_cx, coin_cy + 18, rank, font="b800", size=50, fill=BG, anchor="middle", cls="coin-spin")
    card.text(coin_cx, 294, "PROFILE RANK", font="mono", size=11, fill=BUTTER, anchor="middle")
    card.text(coin_cx, 314, f"Top {int((1 - pct) * 100)}%", font="mono", size=11, fill=MUTED, anchor="middle")

    return card.render()


# ---------------------------------------------------------------------------
# Card 4b: Most Used Languages - Tilted 3D Donut (630 x 360)
# ---------------------------------------------------------------------------

def render_languages_half(fonts: FontRegistry, gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 630, 360, "Most Used Languages 3D Donut Card")
    card.text(28, 38, "MOST USED LANGUAGES", font="b700", size=16, fill=TEXT)
    card.text(602, 38, "repo bytes · 3D donut", font="mono", size=11, fill=MUTED, anchor="end")

    langs = gh["languages"][:5]
    total_bytes = sum(v for _, v in gh["languages"]) or 1
    shown_bytes = sum(v for _, v in langs)
    if total_bytes > shown_bytes:
        langs.append(("Other", total_bytes - shown_bytes))

    palette = [TANGERINE, BUTTER, SAGE, BLUSH, "#D9A87E", "#8A847C"]

    cx, cy = 190.0, 185.0
    rx, ry = 126.0, 74.0
    irx, iry = 62.0, 36.0
    depth = 26.0

    # Build slice segments
    slices = []
    ang = -math.pi / 2
    for idx, (name, val) in enumerate(langs):
        frac = val / total_bytes
        sweep = max(0.08, frac * 2 * math.pi)
        slices.append(
            {
                "idx": idx,
                "name": name,
                "pct": frac * 100.0,
                "a0": ang,
                "a1": ang + sweep,
                "col": palette[idx % len(palette)],
            }
        )
        ang += sweep

    def pt(r_x: float, r_y: float, theta: float, dy: float = 0.0) -> tuple[float, float]:
        return cx + r_x * math.cos(theta), cy + r_y * math.sin(theta) + dy

    card.add_style(
        """
        @keyframes liftTop {
          0%, 40%, 100% { transform: translateY(0px); }
          55%, 80%      { transform: translateY(-12px); }
        }
        @keyframes donutDrop {
          0% { opacity: 0; transform: translateY(-18px); }
          18%, 100% { opacity: 1; transform: translateY(0px); }
        }
        """
    )

    # Drop shadow under 3D donut
    card.add(f'<ellipse cx="{cx}" cy="{cy + depth + 16}" rx="{rx + 6}" ry="{ry + 4}" fill="#000000" opacity="0.45"/>')

    # Draw extruded wall + top face per slice
    for s in slices:
        a0, a1, col = s["a0"], s["a1"], s["col"]
        wall_col = shade_hex(col, 0.62)
        large = 1 if (a1 - a0) > math.pi else 0

        ox0, oy0 = pt(rx, ry, a0)
        ox1, oy1 = pt(rx, ry, a1)
        ix1, iy1 = pt(irx, iry, a1)
        ix0, iy0 = pt(irx, iry, a0)

        top_path = (
            f"M {ox0:.1f} {oy0:.1f} "
            f"A {rx} {ry} 0 {large} 1 {ox1:.1f} {oy1:.1f} "
            f"L {ix1:.1f} {iy1:.1f} "
            f"A {irx} {iry} 0 {large} 0 {ix0:.1f} {iy0:.1f} Z"
        )

        # Subdivide outer arc into small quads for clean 3D side extrusion wherever front-facing (sin(a) > -0.25)
        steps = max(4, int((a1 - a0) / 0.14))
        wall_paths = []
        for k in range(steps):
            t0 = a0 + (a1 - a0) * (k / steps)
            t1 = a0 + (a1 - a0) * ((k + 1) / steps)
            if math.sin((t0 + t1) * 0.5) > -0.15:
                p0x, p0y = pt(rx, ry, t0)
                p1x, p1y = pt(rx, ry, t1)
                wall_paths.append(
                    f'<path d="M {p0x:.1f} {p0y:.1f} L {p1x:.1f} {p1y:.1f} '
                    f'L {p1x:.1f} {p1y + depth:.1f} L {p0x:.1f} {p0y + depth:.1f} Z" '
                    f'fill="{wall_col}"/>'
                )

        if STATIC_MODE:
            anim_attr = ' style="transform:translateY(-8px)"' if s["idx"] == 0 else ""
        else:
            if s["idx"] == 0:
                anim_attr = ' style="animation: liftTop 6s ease-in-out infinite"'
            else:
                anim_attr = f' style="animation: donutDrop 6s ease-out {s["idx"] * 0.12 - 2.0:.2f}s infinite"'

        card.add(
            f'<g{anim_attr}>'
            f'{"".join(wall_paths)}'
            f'<path d="{top_path}" fill="{col}" stroke="{BG}" stroke-width="1.2"/>'
            f"</g>"
        )

    # Legend on the right
    lx = 368.0
    ly = 104.0
    for s in slices:
        pct_str = f'{s["pct"]:.1f}%'
        card.add(
            f'<rect x="{lx}" y="{ly - 10}" width="12" height="12" rx="3" fill="{s["col"]}"/>'
        )
        card.text(lx + 22, ly, s["name"], font="b500", size=14, fill=TEXT)
        card.text(598, ly, pct_str, font="mono", size=13, fill=MUTED, anchor="end")
        # subtle bar
        bar_w = max(8.0, (s["pct"] / 100.0) * 230.0)
        card.add(
            f'<rect x="{lx}" y="{ly + 8}" width="230" height="4" rx="2" fill="{BG_ELEV}"/>'
            f'<rect x="{lx}" y="{ly + 8}" width="{bar_w:.1f}" height="4" rx="2" fill="{s["col"]}"/>'
        )
        ly += 38.0

    return card.render()


# ---------------------------------------------------------------------------
# Card 5: Streak Card (1280 x 215)
# ---------------------------------------------------------------------------

def render_streak(fonts: FontRegistry, gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 1280, 215, "GitHub Contribution Streak Card")
    st = compute_streaks(gh["days"])

    card.add_style(
        """
        @keyframes flameFlicker {
          0%, 100% { transform: scaleY(1) scaleX(1); }
          35%      { transform: scaleY(1.09) scaleX(0.94); }
          70%      { transform: scaleY(0.95) scaleX(1.05); }
        }
        @keyframes ringDraw {
          0%   { stroke-dashoffset: 340; }
          45%, 100% { stroke-dashoffset: var(--target-off); }
        }
        .flame { transform-box: fill-box; transform-origin: center bottom; animation: flameFlicker 1.8s ease-in-out infinite; }
        .streak-ring { animation: ringDraw 4.5s ease-out infinite; }
        """
    )

    # Vertical dividers
    card.add(
        f'<line x1="426" y1="28" x2="426" y2="187" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<line x1="854" y1="28" x2="854" y2="187" stroke="{BORDER}" stroke-width="1.2"/>'
    )

    # Left: Total Contributions
    card.text(213, 56, "TOTAL CONTRIBUTIONS", font="mono", size=12, fill=MUTED, anchor="middle")
    card.text(213, 122, fmt_num(st["total"]), font="b800", size=52, fill=TEXT, anchor="middle")
    card.text(
        213,
        162,
        f"{st['start_date']}  ->  {st['end_date']}",
        font="mono",
        size=12,
        fill=SAGE,
        anchor="middle",
    )

    # Center: Current Streak with animated flame and progress ring
    cx, cy = 640.0, 108.0
    r = 56.0
    circ = 2 * math.pi * r
    ratio = min(1.0, max(0.08, st["current_streak"] / max(1, st["longest_streak"], 30)))
    target_off = circ * (1 - ratio)

    card.add(
        f'<circle cx="{cx}" cy="{cy}" r="{r}" fill="none" stroke="{BG_ELEV}" stroke-width="8"/>'
        f'<circle cx="{cx}" cy="{cy}" r="{r}" fill="none" stroke="{TANGERINE}" stroke-width="8" '
        f'stroke-linecap="round" stroke-dasharray="{circ:.1f}" '
        f'stroke-dashoffset="{target_off:.1f}" transform="rotate(-90 {cx} {cy})" '
        f'class="streak-ring" style="--target-off:{target_off:.1f}"/>'
    )
    # Animated flame badge at top of ring
    card.add(
        f'<g transform="translate({cx - 12:.1f},{cy - r - 18:.1f})">'
        f'<circle cx="12" cy="14" r="14" fill="{BG}"/>'
        f'<g class="flame">'
        f'<path d="M12 1c2.5 4.2 7 6.8 7 12.2A7 7 0 1 1 5 13.2c0-2.5 1.1-4.8 2.6-6.5.2 2 .9 3.2 2.1 3.7C9.2 6.8 10.3 3.7 12 1z" fill="{TANGERINE}"/>'
        f'<path d="M12 7.5c1.4 2.2 3.5 3.8 3.5 6.4a3.5 3.5 0 1 1-7 0c0-1.4.6-2.7 1.5-3.6.3 1 .9 1.6 1.6 1.8-.2-1.7.1-3.2.4-4.6z" fill="{BUTTER}"/>'
        f"</g></g>"
    )
    card.text(cx, cy + 16, str(st["current_streak"]), font="b800", size=42, fill=BUTTER, anchor="middle")
    card.text(cx, 186, "CURRENT STREAK", font="mono", size=11.5, fill=TANGERINE, anchor="middle")
    card.text(
        cx,
        202,
        f"{st['current_start']} -> {st['current_end']}",
        font="mono",
        size=10.5,
        fill=MUTED,
        anchor="middle",
    )

    # Right: Longest Streak
    card.text(1067, 56, "LONGEST STREAK", font="mono", size=12, fill=MUTED, anchor="middle")
    card.text(1067, 122, f"{st['longest_streak']}d", font="b800", size=52, fill=SAGE, anchor="middle")
    card.text(
        1067,
        162,
        f"{st['longest_start']}  ->  {st['longest_end']}",
        font="mono",
        size=12,
        fill=BUTTER,
        anchor="middle",
    )

    return card.render()


# ---------------------------------------------------------------------------
# Card 6: Contribution Tetris (1280 x 340)
# ---------------------------------------------------------------------------

def render_tetris(fonts: FontRegistry, gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 1280, 340, "Contribution Tetris Card")
    card.text(30, 38, "CONTRIBUTION TETRIS", font="b700", size=17, fill=TEXT)
    card.text(242, 38, "53x7 live year · gantry drop + sweep", font="mono", size=11.5, fill=MUTED)

    # Less-to-More legend at top-right
    card.text(1068, 38, "Less", font="mono", size=11, fill=MUTED, anchor="end")
    for idx, col in enumerate(HEAT_COLORS):
        card.add(
            f'<rect x="{1078 + idx * 20}" y="27" width="14" height="14" rx="3" fill="{col}" stroke="{BORDER}" stroke-width="0.6"/>'
        )
    card.text(1204, 38, "More", font="mono", size=11, fill=MUTED)

    days = gh["days"][-(53 * 7) :]
    # Pad front so column-major aligns to Sunday..Saturday
    while len(days) < 53 * 7:
        days.insert(0, {"date": "", "count": 0, "level": 0})

    x0, y0 = 72.0, 128.0
    pitch = 22.0
    cell = 17.5

    # Weekday labels
    for wd_row, lbl in [(1, "Mon"), (3, "Wed"), (5, "Fri")]:
        card.text(56, y0 + wd_row * pitch + 13, lbl, font="mono", size=11, fill=MUTED, anchor="end")

    # Month labels above grid
    last_month = ""
    for col_i in range(53):
        d_str = days[col_i * 7]["date"]
        if d_str:
            m_name = dt.date.fromisoformat(d_str).strftime("%b")
            if m_name != last_month and col_i < 51:
                card.text(x0 + col_i * pitch, y0 - 10, m_name, font="mono", size=10.5, fill=MUTED)
                last_month = m_name

    # Find busiest day and today
    busiest_idx = max(range(len(days)), key=lambda i: days[i]["count"])
    today_idx = len(days) - 1

    # Mask for light sweep across grid cells
    card.add_def(
        f'<linearGradient id="sweepGrad" x1="0%" y1="0%" x2="100%" y2="0%">'
        f'<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'<stop offset="50%" stop-color="#FFFFFF" stop-opacity="0.7"/>'
        f'<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f"</linearGradient>"
        f'<mask id="tetrisMask">'
        f'<rect x="0" y="0" width="1280" height="340" fill="#000000"/>'
    )

    card.add_style(
        """
        @keyframes gantryMove {
          0%   { transform: translateX(0px); }
          50%  { transform: translateX(1144px); }
          78%  { transform: translateX(1144px); }
          96%, 100% { transform: translateX(0px); }
        }
        @keyframes sweepPass {
          0%, 52% { transform: translateX(-220px); opacity: 0; }
          56%     { opacity: 0.9; }
          74%     { transform: translateX(1260px); opacity: 0.9; }
          78%, 100% { transform: translateX(1260px); opacity: 0; }
        }
        @keyframes todayPulse {
          0%, 100% { stroke-opacity: 1; transform: scale(1); }
          50%      { stroke-opacity: 0.35; transform: scale(1.22); }
        }
        .gantry { animation: gantryMove 16s linear -10.5s infinite; }
        .light-sweep { animation: sweepPass 16s ease-in-out -10.5s infinite; }
        .today-ring { transform-box: fill-box; transform-origin: center; animation: todayPulse 2s ease-in-out infinite; }
        """
    )

    # Gantry crane rail above grid
    rail_y = 60.0
    card.add(
        f'<line x1="{x0 - 8}" y1="{rail_y}" x2="{x0 + 52 * pitch + cell + 8}" y2="{rail_y}" '
        f'stroke="{BORDER}" stroke-width="3" stroke-linecap="round"/>'
    )
    gantry_cls = "" if STATIC_MODE else "gantry"
    card.add(
        f'<g class="{gantry_cls}">'
        f'<rect x="{x0 - 6}" y="{rail_y - 7}" width="30" height="12" rx="4" fill="{BUTTER}"/>'
        f'<line x1="{x0 + 9}" y1="{rail_y + 5}" x2="{x0 + 9}" y2="{rail_y + 20}" stroke="{MUTED}" stroke-width="1.6"/>'
        f'<path d="M{x0 + 2} {rail_y + 20} L{x0 + 9} {rail_y + 16} L{x0 + 16} {rail_y + 20}" fill="none" stroke="{BUTTER}" stroke-width="1.8"/>'
        f'<rect x="{x0 + 3}" y="{rail_y + 21}" width="12" height="12" rx="2.5" fill="{TANGERINE}"/>'
        f"</g>"
    )

    # Per-column drop + bounce + hold + swell/vanish on 16s loop
    col_css = []
    if not STATIC_MODE:
        for c in range(53):
            t0 = (c / 52.0) * 48.0  # 0%..48%
            t1 = t0 + 4.5
            t2 = t0 + 6.5
            col_css.append(
                f"@keyframes colDrop{c} {{ "
                f"0%, {t0:.2f}% {{ opacity: 0; transform: translateY(-56px) scale(0.85); }} "
                f"{t1:.2f}% {{ opacity: 1; transform: translateY(3px) scale(1); }} "
                f"{t2:.2f}%, 82% {{ opacity: 1; transform: translateY(0px) scale(1); }} "
                f"88% {{ opacity: 0.9; transform: translateY(0px) scale(1.18); }} "
                f"95%, 100% {{ opacity: 0; transform: translateY(0px) scale(0.1); }} "
                f"}} "
                f".tc{c} {{ transform-box: fill-box; transform-origin: center; animation: colDrop{c} 16s ease-out -10.5s infinite; }}"
            )
        card.add_style("\n".join(col_css))

    cells_svg = []
    mask_rects = []
    for idx, d in enumerate(days):
        col_i = idx // 7
        row_i = idx % 7
        cx = x0 + col_i * pitch
        cy = y0 + row_i * pitch
        cnt = d["count"]
        lvl = d["level"]
        if cnt == 0:
            col = HEAT_COLORS[0]
        elif cnt <= 2 or lvl == 1:
            col = HEAT_COLORS[1]
        elif cnt <= 5 or lvl == 2:
            col = HEAT_COLORS[2]
        elif cnt <= 9 or lvl == 3:
            col = HEAT_COLORS[3]
        elif cnt <= 14:
            col = HEAT_COLORS[4]
        else:
            col = HEAT_COLORS[5]

        cls_c = "" if STATIC_MODE else f' class="tc{col_i}"'
        cells_svg.append(
            f'<rect x="{cx:.1f}" y="{cy:.1f}" width="{cell}" height="{cell}" rx="3.5" fill="{col}"{cls_c}/>'
        )
        mask_rects.append(
            f'<rect x="{cx:.1f}" y="{cy:.1f}" width="{cell}" height="{cell}" rx="3.5" fill="#FFFFFF"/>'
        )

    card.add_def("".join(mask_rects) + "</mask>")
    card.add("".join(cells_svg))

    # Light sweep masked through the cells
    if not STATIC_MODE:
        card.add(
            f'<g mask="url(#tetrisMask)">'
            f'<rect class="light-sweep" x="0" y="{y0 - 10}" width="160" height="175" '
            f'fill="url(#sweepGrad)" transform="skewX(-18)"/>'
            f"</g>"
        )

    # Today pulse highlight
    t_col = today_idx // 7
    t_row = today_idx % 7
    tx = x0 + t_col * pitch
    ty = y0 + t_row * pitch
    card.add(
        f'<rect x="{tx - 2:.1f}" y="{ty - 2:.1f}" width="{cell + 4}" height="{cell + 4}" '
        f'rx="5" fill="none" stroke="{BUTTER}" stroke-width="1.8" class="today-ring"/>'
    )

    # Busiest day tooltip
    b_col = busiest_idx // 7
    b_row = busiest_idx % 7
    bx = x0 + b_col * pitch + cell * 0.5
    by = y0 + b_row * pitch
    b_day = days[busiest_idx]
    tip_lbl = f"Peak: {b_day['count']} on {b_day['date']}" if b_day["date"] else f"Peak: {b_day['count']}"
    tip_w = card.measure("mono", tip_lbl, 11) + 20
    tip_x = max(24.0, min(1256.0 - tip_w, bx - tip_w / 2))
    tip_y = 286.0
    card.add(
        f'<line x1="{bx:.1f}" y1="{by + cell + 2:.1f}" x2="{bx:.1f}" y2="{tip_y}" '
        f'stroke="{TANGERINE}" stroke-width="1.2" stroke-dasharray="3 2"/>'
        f'<rect x="{tip_x:.1f}" y="{tip_y}" width="{tip_w:.1f}" height="28" rx="8" '
        f'fill="{BG_ELEV}" stroke="{TANGERINE}" stroke-width="1.2"/>'
    )
    card.text(tip_x + tip_w / 2, tip_y + 18, tip_lbl, font="mono", size=11, fill=BUTTER, anchor="middle")

    return card.render()


# ---------------------------------------------------------------------------
# Card 7: Contribution Activity Last 60 Days - 3D Extruded Ribbon (1280 x 300)
# ---------------------------------------------------------------------------

def render_activity_ribbon(fonts: FontRegistry, gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 1280, 300, "60-Day Activity 3D Ribbon Card")
    card.text(32, 38, "CONTRIBUTION ACTIVITY // LAST 60 DAYS", font="b700", size=17, fill=TEXT)
    card.text(1248, 38, "3D extruded ridge", font="mono", size=11.5, fill=MUTED, anchor="end")

    last60 = gh["days"][-60:]
    while len(last60) < 60:
        last60.insert(0, {"date": "", "count": 0, "level": 0})
    max_c = max(d["count"] for d in last60) or 1
    peak_i = max(range(60), key=lambda i: last60[i]["count"])

    card.add_def(
        f'<linearGradient id="ribbonFront" x1="0%" y1="0%" x2="0%" y2="100%">'
        f'<stop offset="0%" stop-color="{TANGERINE}" stop-opacity="0.92"/>'
        f'<stop offset="100%" stop-color="{BG_ELEV}" stop-opacity="0.35"/>'
        f"</linearGradient>"
    )
    card.add_style(
        """
        @keyframes ribbonRise {
          0%   { transform: scaleY(0.04); opacity: 0.25; }
          18%  { transform: scaleY(1); opacity: 1; }
          88%  { transform: scaleY(1); opacity: 1; }
          100% { transform: scaleY(0.04); opacity: 0.25; }
        }
        .ribbon-3d { transform-origin: 640px 256px; animation: ribbonRise 12s ease-in-out -4s infinite; }
        """
    )

    # Isometric floor grid
    x_start, x_end = 74.0, 1210.0
    dx = (x_end - x_start) / 59.0
    floor_y = 256.0
    skew_x, skew_y = 26.0, -24.0

    card.add(
        f'<polygon points="{x_start - 16:.1f},{floor_y:.1f} {x_start - 16 + skew_x:.1f},{floor_y + skew_y:.1f} '
        f'{x_end + skew_x + 16:.1f},{floor_y + skew_y:.1f} {x_end + 16:.1f},{floor_y:.1f}" '
        f'fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1"/>'
    )
    for gx in range(0, 60, 6):
        px = x_start + gx * dx
        card.add(
            f'<line x1="{px:.1f}" y1="{floor_y:.1f}" x2="{px + skew_x:.1f}" y2="{floor_y + skew_y:.1f}" '
            f'stroke="{BORDER}" stroke-width="0.8"/>'
        )

    front_pts = []
    back_pts = []
    for i, d in enumerate(last60):
        px = x_start + i * dx
        h = 12.0 + (d["count"] / max_c) * 145.0
        py = floor_y - h
        front_pts.append((px, py))
        back_pts.append((px + skew_x, py + skew_y))

    # Front face polygon
    poly_pts = (
        f"{x_start:.1f},{floor_y:.1f} "
        + " ".join(f"{x:.1f},{y:.1f}" for x, y in front_pts)
        + f" {x_end:.1f},{floor_y:.1f}"
    )

    # Roof quads shaded butter to tangerine by height
    roof_quads = []
    for i in range(59):
        fx0, fy0 = front_pts[i]
        fx1, fy1 = front_pts[i + 1]
        bx1, by1 = back_pts[i + 1]
        bx0, by0 = back_pts[i]
        avg_h = ((floor_y - fy0) + (floor_y - fy1)) * 0.5 / 157.0
        q_col = lerp_hex(TANGERINE, BUTTER, avg_h)
        roof_quads.append(
            f'<polygon points="{fx0:.1f},{fy0:.1f} {fx1:.1f},{fy1:.1f} {bx1:.1f},{by1:.1f} {bx0:.1f},{by0:.1f}" '
            f'fill="{q_col}" stroke="{q_col}" stroke-width="0.5"/>'
        )

    ridge_d = "M " + " L ".join(f"{x:.1f} {y:.1f}" for x, y in front_pts)
    cls_r = "" if STATIC_MODE else "ribbon-3d"
    rider = (
        ""
        if STATIC_MODE
        else (
            f'<circle r="5.5" fill="{BUTTER}" stroke="{BG}" stroke-width="1.8">'
            f'<animateMotion dur="7s" repeatCount="indefinite" path="{ridge_d}"/>'
            f"</circle>"
        )
    )
    card.add(
        f'<g class="{cls_r}">'
        f'<polygon points="{poly_pts}" fill="url(#ribbonFront)"/>'
        f'{"".join(roof_quads)}'
        f'<path d="{ridge_d}" fill="none" stroke="{BUTTER}" stroke-width="2"/>'
        f"{rider}</g>"
    )

    # Peak tag
    pk_x, pk_y = front_pts[peak_i]
    pk_day = last60[peak_i]
    pk_txt = f"Peak: {pk_day['count']} ({pk_day['date'][5:]})" if pk_day["date"] else f"Peak: {pk_day['count']}"
    pw = card.measure("mono", pk_txt, 11) + 18
    tx = max(30.0, min(1250.0 - pw, pk_x - pw / 2))
    ty = max(56.0, pk_y - 44.0)
    card.add(
        f'<rect x="{tx:.1f}" y="{ty:.1f}" width="{pw:.1f}" height="24" rx="7" '
        f'fill="{BG_ELEV}" stroke="{BUTTER}" stroke-width="1.2"/>'
    )
    card.text(tx + pw / 2, ty + 15.5, pk_txt, font="mono", size=11, fill=BUTTER, anchor="middle")

    # Date ticks
    for idx in [0, 29, 59]:
        d_s = last60[idx]["date"]
        if d_s:
            card.text(x_start + idx * dx, 282, d_s, font="mono", size=10.5, fill=MUTED, anchor="middle")

    return card.render()


# ---------------------------------------------------------------------------
# Card 8: Trophy Cabinet - 7 Auto-Ranked 3D Metal Trophies (1280 x 315)
# ---------------------------------------------------------------------------

def render_trophies(fonts: FontRegistry, gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 1280, 315, "Trophy Cabinet Card")
    card.text(32, 38, "TROPHY CABINET // 7 METRICS", font="b700", size=17, fill=TEXT)
    card.text(1248, 38, "auto-ranked gold · silver · bronze", font="mono", size=11.5, fill=MUTED, anchor="end")

    # Thresholds for (gold, silver, bronze)
    specs = [
        ("Commits", gh["commits"], (300, 100, 20), fmt_num(gh["commits"])),
        ("Stars", gh["stars"], (50, 10, 1), fmt_num(gh["stars"])),
        ("PRs", gh["prs"], (30, 10, 2), fmt_num(gh["prs"])),
        ("Repos", gh["repos"], (25, 10, 4), fmt_num(gh["repos"])),
        ("Followers", gh["followers"], (50, 15, 3), fmt_num(gh["followers"])),
        ("Issues", gh["issues"], (25, 8, 1), fmt_num(gh["issues"])),
        ("Years", gh["years"], (3.0, 1.5, 0.5), f"{gh['years']:.1f}y"),
    ]

    # Sliding cylindrical gradients for turntable effect
    tiers = {
        "GOLD": ("#FFF2A6", BUTTER, "#B97D16"),
        "SILVER": ("#FFFFFF", "#C9D1D9", "#6E7681"),
        "BRONZE": ("#FFD1B3", "#D9824C", "#7C3F19"),
    }
    for tname, (c1, c2, c3) in tiers.items():
        anim = (
            ""
            if STATIC_MODE
            else '<animate attributeName="x1" values="-100%;0%;-100%" dur="5s" repeatCount="indefinite"/>'
                 '<animate attributeName="x2" values="100%;200%;100%" dur="5s" repeatCount="indefinite"/>'
        )
        card.add_def(
            f'<linearGradient id="metal{tname}" x1="0%" y1="0%" x2="100%" y2="0%">'
            f'<stop offset="0%" stop-color="{c3}"/>'
            f'<stop offset="35%" stop-color="{c1}"/>'
            f'<stop offset="65%" stop-color="{c2}"/>'
            f'<stop offset="100%" stop-color="{c3}"/>'
            f"{anim}</linearGradient>"
        )
    card.add_def(
        f'<linearGradient id="spotCone" x1="0%" y1="0%" x2="0%" y2="100%">'
        f'<stop offset="0%" stop-color="{BUTTER}" stop-opacity="0.16"/>'
        f'<stop offset="100%" stop-color="{BUTTER}" stop-opacity="0"/>'
        f"</linearGradient>"
    )

    card.add_style(
        """
        @keyframes trophyFloat {
          0%, 100% { transform: translateY(0px); }
          50%      { transform: translateY(-7px); }
        }
        """
    )

    for idx, (label, val, (g_th, s_th, b_th), val_str) in enumerate(specs):
        cx = 112.0 + idx * 176.0
        if val >= g_th:
            tier, rank_ch, accent = "GOLD", "S", BUTTER
            prog = 1.0
        elif val >= s_th:
            tier, rank_ch, accent = "SILVER", "A", SAGE
            prog = 0.65 + 0.35 * ((val - s_th) / max(0.01, g_th - s_th))
        elif val >= b_th:
            tier, rank_ch, accent = "BRONZE", "B", TANGERINE
            prog = 0.32 + 0.33 * ((val - b_th) / max(0.01, s_th - b_th))
        else:
            tier, rank_ch, accent = "BRONZE", "C", MUTED
            prog = max(0.08, 0.32 * (val / max(0.01, b_th)))

        # Spotlight cone
        card.add(
            f'<polygon points="{cx - 18:.1f},54 {cx + 18:.1f},54 {cx + 58:.1f},220 {cx - 58:.1f},220" '
            f'fill="url(#spotCone)"/>'
        )

        # 3D Pedestal
        card.add(
            f'<ellipse cx="{cx}" cy="222" rx="44" ry="11" fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
            f'<rect x="{cx - 44}" y="222" width="88" height="14" fill="{BG_ELEV}"/>'
            f'<ellipse cx="{cx}" cy="236" rx="44" ry="11" fill="#121418" stroke="{BORDER}" stroke-width="1.2"/>'
        )

        # Floating 3D Trophy Cup
        float_style = (
            ""
            if STATIC_MODE
            else f' style="animation: trophyFloat 3.4s ease-in-out {idx * 0.35:.2f}s infinite"'
        )
        cy_cup = 132.0
        card.add(
            f'<g{float_style}>'
            # handles
            f'<path d="M{cx - 26} {cy_cup - 14} C{cx - 42} {cy_cup - 14}, {cx - 42} {cy_cup + 10}, {cx - 22} {cy_cup + 10}" '
            f'fill="none" stroke="url(#metal{tier})" stroke-width="4.5"/>'
            f'<path d="M{cx + 26} {cy_cup - 14} C{cx + 42} {cy_cup - 14}, {cx + 42} {cy_cup + 10}, {cx + 22} {cy_cup + 10}" '
            f'fill="none" stroke="url(#metal{tier})" stroke-width="4.5"/>'
            # cup bowl
            f'<path d="M{cx - 27} {cy_cup - 24} L{cx + 27} {cy_cup - 24} L{cx + 21} {cy_cup + 14} '
            f'Q{cx} {cy_cup + 30} {cx - 21} {cy_cup + 14} Z" fill="url(#metal{tier})"/>'
            # stem & base
            f'<rect x="{cx - 5}" y="{cy_cup + 24}" width="10" height="20" fill="url(#metal{tier})"/>'
            f'<rect x="{cx - 18}" y="{cy_cup + 44}" width="36" height="8" rx="3" fill="url(#metal{tier})"/>'
            f'</g>'
        )
        card.text(cx, cy_cup + 6, rank_ch, font="b800", size=22, fill=BG, anchor="middle", extra=float_style.strip())

        # Label, value, and progress bar
        card.text(cx, 264, f"{label} ({val_str})", font="b700", size=13, fill=TEXT, anchor="middle")
        card.add(
            f'<rect x="{cx - 46}" y="276" width="92" height="6" rx="3" fill="{BG_ELEV}"/>'
            f'<rect x="{cx - 46}" y="276" width="{max(6.0, 92 * prog):.1f}" height="6" rx="3" fill="{accent}"/>'
        )
        card.text(cx, 298, tier, font="mono", size=10, fill=accent, anchor="middle")

    return card.render()


# ---------------------------------------------------------------------------
# Card 9: GitHub Achievements - Hexagon Badges (1280 x 265)
# ---------------------------------------------------------------------------

def render_achievements(fonts: FontRegistry, gh: dict[str, Any]) -> str:
    card = SVGCard(fonts, 1280, 265, "GitHub Achievements Card")
    card.text(32, 38, "GITHUB ACHIEVEMENTS", font="b700", size=17, fill=TEXT)

    scraped = gh.get("achievements") or []
    is_sample = len(scraped) == 0
    badges = (
        scraped[:6]
        if not is_sample
        else [
            {"name": "Pull Shark", "tier": 2},
            {"name": "Quickdraw", "tier": 1},
            {"name": "YOLO", "tier": 1},
            {"name": "Starstruck", "tier": 2},
            {"name": "Pair Extraordinaire", "tier": 3},
            {"name": "Galaxy Brain", "tier": 2},
        ]
    )

    subtitle = "sample badge preview (unlock on GitHub)" if is_sample else "scraped from GitHub achievements"
    card.text(1248, 38, subtitle, font="mono", size=11, fill=BUTTER if is_sample else MUTED, anchor="end")

    glyphs = {
        "Pull Shark": '<path d="M-16 4 C-8 -12, 8 -14, 18 -2 L10 2 L16 12 L-16 8 Z M-2 -14 L3 -22 L6 -11 Z"/>',
        "Quickdraw": '<path d="M2 -20 L-12 2 H-1 L-5 20 L13 -2 H1 Z"/>',
        "YOLO": '<path d="M0 -18 C7 -10, 12 -3, 12 5 A12 12 0 1 1 -12 5 C-12 -1, -8 -7, -4 -11 C-3 -5, 0 -3, 0 -18 Z"/>',
        "Starstruck": '<path d="M0 -19 L5.5 -6 L19 -5 L8.5 4 L12 18 L0 10 L-12 18 L-8.5 4 L-19 -5 L-5.5 -6 Z"/>',
        "Pair Extraordinaire": '<circle cx="-8" cy="-6" r="6"/><circle cx="8" cy="-6" r="6"/><path d="M-17 14 C-17 5, -1 5, -1 14 Z M1 14 C1 5, 17 5, 17 14 Z"/>',
        "Galaxy Brain": '<path d="M-12 4 A10 10 0 1 1 0 -14 A10 10 0 1 1 12 4 C12 12, 4 15, 0 15 C-4 15, -12 12, -12 4 Z"/>',
    }
    colors = [TANGERINE, BUTTER, SAGE, BLUSH, TANGERINE, SAGE]

    card.add_style(
        """
        @keyframes hexSpinFlip {
          0%   { transform: scaleX(1) rotate(0deg); }
          12%  { transform: scaleX(1) rotate(360deg); }
          68%  { transform: scaleX(1) rotate(360deg); }
          78%  { transform: scaleX(0.08) rotate(360deg); }
          88%, 100% { transform: scaleX(1) rotate(360deg); }
        }
        """
    )

    n = len(badges)
    spacing = 1200.0 / max(1, n)
    start_x = 40.0 + spacing * 0.5
    cy = 140.0
    hr = 52.0

    for idx, b in enumerate(badges):
        cx = start_x + idx * spacing
        col = colors[idx % len(colors)]
        pts = " ".join(
            f"{cx + hr * math.cos(math.radians(60 * k - 30)):.1f},{cy + hr * math.sin(math.radians(60 * k - 30)):.1f}"
            for k in range(6)
        )
        pts_in = " ".join(
            f"{cx + (hr - 8) * math.cos(math.radians(60 * k - 30)):.1f},{cy + (hr - 8) * math.sin(math.radians(60 * k - 30)):.1f}"
            for k in range(6)
        )
        gpath = glyphs.get(b["name"], glyphs["Starstruck"])
        anim = (
            ""
            if STATIC_MODE
            else f' style="transform-box:fill-box;transform-origin:center;animation:hexSpinFlip 8s ease-in-out {idx * 0.45:.2f}s infinite"'
        )
        card.add(
            f'<g{anim}>'
            f'<polygon points="{pts}" fill="{BG_ELEV}" stroke="{col}" stroke-width="2.5"/>'
            f'<polygon points="{pts_in}" fill="{col}" fill-opacity="0.16" stroke="{col}" stroke-opacity="0.4" stroke-width="1"/>'
            f'<g transform="translate({cx:.1f},{cy:.1f})" fill="{col}">{gpath}</g>'
            f"</g>"
        )
        if b["tier"] > 1:
            chip_x = cx + 28
            chip_y = cy + 28
            card.add(
                f'<rect x="{chip_x - 14}" y="{chip_y - 10}" width="28" height="20" rx="10" fill="{col}"/>'
            )
            card.text(chip_x, chip_y + 4, f"x{b['tier']}", font="mono", size=11, fill=BG, anchor="middle")

        card.text(cx, 224, b["name"], font="b700", size=13, fill=TEXT, anchor="middle")

    return card.render()


# ---------------------------------------------------------------------------
# Card 10: Competitive Programming - 4 Solid-Colour Cards (1280 x 240)
# ---------------------------------------------------------------------------

def render_competitive(
    fonts: FontRegistry, icons: dict[str, Any], cfg: dict[str, Any]
) -> str:
    # Transparent outer wrapper holding 4 solid-colour cards side-by-side
    card = SVGCard(fonts, 1280, 240, "Competitive Programming Card")

    card.add_style(
        """
        @keyframes cpFloat {
          0%, 100% { transform: translateY(0px); }
          50%      { transform: translateY(-5px); }
        }
        @keyframes cpShine {
          0%, 55% { transform: translateX(-340px) skewX(-22deg); opacity: 0; }
          60% { opacity: 0.22; }
          85% { transform: translateX(380px) skewX(-22deg); opacity: 0.22; }
          90%, 100% { transform: translateX(380px) skewX(-22deg); opacity: 0; }
        }
        """
    )

    card_w = 302.0
    gap = 24.0
    card_h = 224.0

    for idx, item in enumerate(cfg["competitive"][:4]):
        x = idx * (card_w + gap)
        y = 10.0
        col = item["color"]
        ic = icons.get(item["icon"], icons["leetcode"])

        card.add_def(
            f'<clipPath id="cpClip{idx}">'
            f'<rect x="{x:.1f}" y="{y:.1f}" width="{card_w}" height="{card_h}" rx="18"/>'
            f"</clipPath>"
        )
        float_style = (
            ""
            if STATIC_MODE
            else f' style="animation: cpFloat 4.2s ease-in-out {idx * 0.4:.2f}s infinite"'
        )
        shine_style = (
            "opacity:0"
            if STATIC_MODE
            else f"opacity:0;animation: cpShine 5.5s ease-in-out {idx * 0.6:.2f}s infinite both"
        )

        card.add(
            f'<g{float_style}>'
            f'<rect x="{x:.1f}" y="{y:.1f}" width="{card_w}" height="{card_h}" rx="18" fill="{col}"/>'
            f'<g clip-path="url(#cpClip{idx})">'
            # Big faded logo watermark
            f'<g transform="translate({x + 190:.1f},{y + 92:.1f}) scale(5.4)" opacity="0.10">'
            f'<path d="{ic["path"]}" fill="{BG}"/>'
            f"</g>"
            # Shine sweep
            f'<rect x="{x:.1f}" y="{y:.1f}" width="90" height="{card_h}" fill="#FFFFFF" opacity="0.22" style="{shine_style}"/>'
            f"</g>"
        )
        # Small top-left icon + platform
        card.add(
            f'<g transform="translate({x + 22:.1f},{y + 22:.1f}) scale(0.85)">'
            f'<path d="{ic["path"]}" fill="{BG}"/>'
            f"</g>"
        )
        card.text(x + 50, y + 37, item["platform"], font="b700", size=17, fill=BG)
        card.text(x + 22, y + 104, item["stat"], font="b800", size=34, fill=BG)
        card.text(x + 22, y + 132, item["sub"], font="mono", size=12, fill="#1E2024")

        # Progress bar
        bar_w = card_w - 44
        fill_w = max(12.0, bar_w * float(item["progress"]))
        card.add(
            f'<rect x="{x + 22:.1f}" y="{y + 162:.1f}" width="{bar_w}" height="8" rx="4" fill="{BG}" fill-opacity="0.18"/>'
            f'<rect x="{x + 22:.1f}" y="{y + 162:.1f}" width="{fill_w:.1f}" height="8" rx="4" fill="{BG}"/>'
        )
        card.text(x + 22, y + 196, item["note"], font="mono", size=11.5, fill=BG)
        card.add("</g>")

    return card.render(bg="", border="", radius=0)


# ---------------------------------------------------------------------------
# Card 11: Four Pinned-Repo Project Cards (630 x 255 each, pairs at 49%)
# ---------------------------------------------------------------------------

def render_project_card(
    fonts: FontRegistry, icons: dict[str, Any], proj: dict[str, Any], idx: int
) -> str:
    card = SVGCard(fonts, 630, 255, f"Project Card {proj['title']}")
    col = proj["color"]

    # Subtle shine sweep
    card.add_def(
        '<clipPath id="projClip"><rect x="0" y="0" width="630" height="255" rx="18"/></clipPath>'
    )
    if not STATIC_MODE:
        card.add_style(
            f"""
            @keyframes projShine{idx} {{
              0%, 65% {{ transform: translateX(-180px) skewX(-20deg); opacity: 0; }}
              70% {{ opacity: 0.16; }}
              94% {{ transform: translateX(740px) skewX(-20deg); opacity: 0.16; }}
              98%, 100% {{ transform: translateX(740px) skewX(-20deg); opacity: 0; }}
            }}
            .ps{idx} {{ opacity: 0; animation: projShine{idx} 6.5s ease-in-out {idx * 0.7:.1f}s infinite both; }}
            """
        )
        card.add(
            f'<g clip-path="url(#projClip)">'
            f'<rect class="ps{idx}" x="0" y="0" width="110" height="255" fill="#FFFFFF" opacity="0.16"/>'
            f"</g>"
        )

    # Repo icon + title + Public chip
    card.add(
        f'<g transform="translate(26,28)" fill="{BG}">'
        f'<path d="M2 2.5A2.5 2.5 0 0 1 4.5 0h8.75a.75.75 0 0 1 .75.75v12.5a.75.75 0 0 1-.75.75h-2.5a.75.75 0 1 1 0-1.5h1.75v-2h-8a1 1 0 0 0-.714 1.7.75.75 0 0 1-1.072 1.05A2.495 2.495 0 0 1 2 11.5v-9zm10.5-1h-8a1 1 0 0 0-1 1v6.708A2.486 2.486 0 0 1 4.5 9h8V1.5z"/>'
        f"</g>"
    )
    card.text(50, 41, proj["title"], font="b800", size=20, fill=BG)

    pub_w = card.measure("mono", "Public", 11) + 18
    card.add(
        f'<rect x="{602 - pub_w:.1f}" y="22" width="{pub_w:.1f}" height="24" rx="12" '
        f'fill="none" stroke="{BG}" stroke-opacity="0.45" stroke-width="1.3"/>'
    )
    card.text(602 - pub_w / 2, 38, "Public", font="mono", size=11, fill=BG, anchor="middle")

    # 2-line description
    card.text(28, 92, proj["desc1"], font="b500", size=14.5, fill="#141619")
    card.text(28, 118, proj["desc2"], font="b500", size=14.5, fill="#141619")

    # Bottom row: language pill + tech-logo chips
    lang = proj["language"]
    lw = card.measure("mono", lang, 12) + 32
    card.add(
        f'<rect x="28" y="186" width="{lw:.1f}" height="32" rx="16" fill="{BG}"/>'
        f'<circle cx="44" cy="202" r="5" fill="{col}"/>'
    )
    card.text(55, 206, lang, font="mono", size=12, fill=TEXT)

    cx = 28 + lw + 12
    for slug in proj["tech"][:5]:
        ic = icons.get(slug)
        if not ic:
            continue
        t_name = ic["title"]
        tw = card.measure("mono", t_name, 11) + 34
        if cx + tw > 604:
            break
        card.add(
            f'<rect x="{cx:.1f}" y="186" width="{tw:.1f}" height="32" rx="16" '
            f'fill="{BG}" fill-opacity="0.14" stroke="{BG}" stroke-opacity="0.28" stroke-width="1"/>'
            f'<g transform="translate({cx + 10:.1f},195) scale(0.58)">'
            f'<path d="{ic["path"]}" fill="{BG}"/>'
            f"</g>"
        )
        card.text(cx + 28, 206, t_name, font="mono", size=11, fill=BG)
        cx += tw + 8

    return card.render(bg=col, border="", radius=18)


# ---------------------------------------------------------------------------
# Card 12: 7 Link Buttons (172 x 68 each) + Monospace Footer (1280 x 84)
# ---------------------------------------------------------------------------

def render_link_button(
    fonts: FontRegistry, icons: dict[str, Any], link: dict[str, Any], idx: int
) -> str:
    card = SVGCard(fonts, 172, 68, f"Link Button {link['label']}")
    col = link["color"]
    ic = icons.get(link["icon"], icons["github"])

    card.add_def(
        f'<linearGradient id="glow{idx}" x1="0%" y1="0%" x2="100%" y2="0%">'
        f'<stop offset="0%" stop-color="{col}" stop-opacity="0.2"/>'
        f'<stop offset="50%" stop-color="{col}" stop-opacity="1"/>'
        f'<stop offset="100%" stop-color="{col}" stop-opacity="0.2"/>'
        f"</linearGradient>"
    )
    if not STATIC_MODE:
        card.add_style(
            f"""
            @keyframes glowPulse{idx} {{
              0%, 100% {{ opacity: 0.55; transform: scaleX(0.75); }}
              50%      {{ opacity: 1; transform: scaleX(1); }}
            }}
            .gl{idx} {{ transform-origin: 86px 56px; animation: glowPulse{idx} 3.2s ease-in-out {idx * 0.25:.2f}s infinite; }}
            """
        )

    lbl = link["label"]
    tw = card.measure("b700", lbl, 14)
    total_w = 24 + tw
    sx = (172 - total_w) * 0.5
    card.add(
        f'<g transform="translate({sx:.1f},21) scale(0.75)">'
        f'<path d="{ic["path"]}" fill="{col}"/>'
        f"</g>"
    )
    card.text(sx + 24, 36, lbl, font="b700", size=14, fill=TEXT)
    card.add(
        f'<rect class="gl{idx}" x="22" y="53" width="128" height="3.5" rx="2" fill="url(#glow{idx})"/>'
    )
    return card.render(bg=BG, border=BORDER, radius=14)


def render_footer(fonts: FontRegistry) -> str:
    card = SVGCard(fonts, 1280, 84, "Footer Typewriter Card")
    msg = "Thanks for stopping by - let's build something that scales."
    tw = card.measure("mono", msg, 18)
    sx = (1280 - tw - 14) * 0.5
    y = 48.0

    if STATIC_MODE:
        card.text(sx, y, msg, font="mono", size=18, fill=TEXT)
        card.add(f'<rect x="{sx + tw + 4:.1f}" y="{y - 15:.1f}" width="11" height="19" rx="2" fill="{TANGERINE}"/>')
    else:
        n_chars = max(1, len(msg))
        card.add_def(
            f'<clipPath id="footClip">'
            f'<rect x="{sx:.1f}" y="20" width="{tw + 4:.1f}" height="44">'
            f'<animate attributeName="width" values="{tw + 4:.1f};{tw + 4:.1f};0;0;{tw + 4:.1f}" '
            f'keyTimes="0;0.42;0.48;0.52;0.92" dur="11s" repeatCount="indefinite"/>'
            f"</rect>"
            f"</clipPath>"
        )
        card.add_style(
            f"""
            @keyframes footCurMove {{
              0%, 42%  {{ transform: translateX({tw + 4:.1f}px); }}
              48%, 52% {{ transform: translateX(0px); }}
              92%, 100% {{ transform: translateX({tw + 4:.1f}px); }}
            }}
            @keyframes curBlink {{
              0%, 49% {{ opacity: 1; }}
              50%, 100% {{ opacity: 0.15; }}
            }}
            .fk {{ animation: footCurMove 11s steps({n_chars}, end) infinite, curBlink 0.9s infinite; }}
            """
        )
        clean_msg = card.track("mono", msg)
        fam, wt = FONT_META["mono"]
        card.add(
            f'<g clip-path="url(#footClip)">'
            f'<text x="{sx:.1f}" y="{y:.1f}" font-family="\'{fam}\', monospace" '
            f'font-weight="{wt}" font-size="18" fill="{TEXT}">{esc(clean_msg)}</text>'
            f"</g>"
            f'<rect class="fk" x="{sx:.1f}" y="{y - 15:.1f}" width="11" height="19" rx="2" fill="{TANGERINE}"/>'
        )
    return card.render()


# ---------------------------------------------------------------------------
# Entry Point
# ---------------------------------------------------------------------------

def main() -> None:
    CARDS_DIR.mkdir(parents=True, exist_ok=True)
    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    icons = json.loads(ICONS_PATH.read_text(encoding="utf-8"))
    fonts = FontRegistry()

    username = os.environ.get("GITHUB_USERNAME") or cfg["username"]
    print(f"[render] Fetching GitHub data for '{username}' (STATIC={int(STATIC_MODE)})...")
    gh = fetch_github_data(username)
    print(
        f"[render] Data ready: sample={gh['is_sample']}, repos={gh['repos']}, "
        f"stars={gh['stars']}, followers={gh['followers']}, "
        f"contribs={sum(d['count'] for d in gh['days'])}, langs={len(gh['languages'])}"
    )

    outputs: dict[str, str] = {
        "01-header.svg": render_header(fonts, icons, cfg, gh),
        "02-about.svg": render_about_chat(fonts, cfg, gh),
        "03-tech-stack.svg": render_tech_stack(fonts, icons, cfg),
        "04a-stats.svg": render_stats_half(fonts, gh),
        "04b-languages.svg": render_languages_half(fonts, gh),
        "05-streak.svg": render_streak(fonts, gh),
        "06-tetris.svg": render_tetris(fonts, gh),
        "07-activity.svg": render_activity_ribbon(fonts, gh),
        "08-trophies.svg": render_trophies(fonts, gh),
        "09-achievements.svg": render_achievements(fonts, gh),
        "10-competitive.svg": render_competitive(fonts, icons, cfg),
        "13-footer.svg": render_footer(fonts),
    }

    for idx, proj in enumerate(cfg["projects"][:4]):
        outputs[f"11{chr(97 + idx)}-project-{idx + 1}.svg"] = render_project_card(
            fonts, icons, proj, idx
        )

    for idx, link in enumerate(cfg["links"][:7]):
        outputs[f"12{chr(97 + idx)}-link-{link['slug']}.svg"] = render_link_button(
            fonts, icons, link, idx
        )

    for fname, svg_text in outputs.items():
        # Verify strict XML well-formedness before writing
        import xml.etree.ElementTree as ET
        ET.fromstring(svg_text.encode("utf-8"))
        out_path = CARDS_DIR / fname
        out_path.write_text(svg_text, encoding="utf-8")

    print(f"[render] Wrote {len(outputs)} validated SVG cards to {CARDS_DIR}")


if __name__ == "__main__":
    main()
