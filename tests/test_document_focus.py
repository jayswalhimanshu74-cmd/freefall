"""Regression tests for Windows UIA 'document' focus retention (FOCUS_INPUT_ROLES).

Option B keeps TEXT_ROLES (and keeps_app()) unchanged while allowing Brain._plan()
to retain focus on UIA 'document' controls. SafetyGate must still require
confirmation for Return on Windows.
"""

import asyncio

import pytest

from brain_host import as_brain_host
from freefall.act.executor import Executor
from freefall.act.quartz import DryRunBackend
from freefall.brain.loop import (
    FOCUS_INPUT_ROLES,
    TEXT_ROLES,
    Brain,
    BrainConfig,
    keeps_app,
)
from freefall.capture.ring import FrameRing
from freefall.clock import SessionClock
from freefall.commands import parse_line
from freefall.decide.base import Answer
from freefall.elements import ElementTable
from freefall.safety.gate import SafetyGate


class _StubProvider:
    name = "fake:test"
    coordinate_space = "pixels"


class _LowRiskDecider:
    name = "stub-low-risk"

    async def decide(self, questions, text="", images=()):
        return [Answer(name=q.name, kind=q.kind, score=0.0) for q in questions]


def _make_table() -> ElementTable:
    return ElementTable(
        table="t1",
        frame_seq=1,
        width=800,
        height=600,
        elements={
            1: {"role": "document", "title": "Text Editor", "x": 10, "y": 50, "w": 780, "h": 500},
            2: {"role": "button", "title": "OK", "x": 650, "y": 560, "w": 80, "h": 30},
            3: {"role": "field", "title": "Search", "x": 10, "y": 10, "w": 200, "h": 28},
        },
    )


def _make_brain(table: ElementTable | None = None, platform: str = "windows") -> Brain:
    clock = SessionClock()
    gate = SafetyGate(_LowRiskDecider(), live=False, platform=platform, threshold=0.6)
    executor = Executor(DryRunBackend(), clock, live=False)
    cfg = BrainConfig(dry_run=True, platform=platform, background=True)
    brain = Brain(
        provider=_StubProvider(),
        decider=_LowRiskDecider(),
        ring=FrameRing(4),
        executor=executor,
        gate=gate,
        clock=clock,
        config=cfg,
    )
    brain.table = table
    return brain


def _cmd(line: str, table: ElementTable | None = None):
    return parse_line(line, width=800, height=600, elements=table)


@pytest.fixture(autouse=True)
def _windows_brain_host(monkeypatch):
    as_brain_host(monkeypatch, "windows")


def test_focus_input_roles_preserves_text_roles():
    assert "document" not in TEXT_ROLES
    assert FOCUS_INPUT_ROLES == TEXT_ROLES | {"document"}


def test_uia_document_focus_retained_after_click():
    table = _make_table()
    brain = _make_brain(table)
    brain._plan(_cmd("click 200 200", table))
    assert brain._focus is not None
    assert brain._focus["role"] == "document"
    plan = brain._plan(_cmd("press return", table))
    assert len(plan["targets"]) == 1
    assert plan["targets"][0]["role"] == "document"


def test_uia_document_focus_retained_after_el_press():
    table = _make_table()
    brain = _make_brain(table)
    brain._plan(_cmd("press #1", table))
    assert brain._focus is not None
    assert brain._focus["role"] == "document"
    plan = brain._plan(_cmd("press return", table))
    assert plan["targets"][0]["role"] == "document"


def test_uia_document_focus_retained_across_type_and_cleared_by_tab():
    table = _make_table()
    brain = _make_brain(table)
    brain._plan(_cmd("click 200 200", table))
    brain._plan(_cmd('type "hello"', table))
    assert brain._plan(_cmd("press return", table))["targets"][0]["role"] == "document"

    brain._plan(_cmd('type "a\\tb"', table))
    assert brain._focus is None
    assert brain._plan(_cmd("press return", table))["targets"] == []


def test_button_focus_is_not_retained():
    table = _make_table()
    brain = _make_brain(table)
    brain._plan(_cmd("click 200 200", table))
    assert brain._focus is not None
    brain._plan(_cmd("click 680 575", table))
    assert brain._focus is None

    brain._plan(_cmd("press #1", table))
    assert brain._focus is not None
    brain._plan(_cmd("press #2", table))
    assert brain._focus is None


def test_keeps_app_unchanged_for_document_and_field():
    table = _make_table()
    doc = table.get(1)
    field = table.get(3)
    assert keeps_app(_cmd("click 200 200", table), doc, None, frozenset(), clicks_keep_app=True) is False
    assert keeps_app(_cmd("press #1", table), doc, None, frozenset(), clicks_keep_app=True) is False
    assert keeps_app(_cmd("press return", table), None, doc, frozenset(), clicks_keep_app=True) is False
    assert keeps_app(_cmd("press #3", table), field, None, frozenset(), clicks_keep_app=True) is True
    assert keeps_app(_cmd("press return", table), None, field, frozenset(), clicks_keep_app=True) is True


def test_safety_gate_still_confirms_return_on_windows():
    table = _make_table()
    brain = _make_brain(table, platform="windows")
    brain._plan(_cmd("click 200 200", table))
    ret_cmd = _cmd("press return", table)
    plan = brain._plan(ret_cmd)

    # Even with risk=0.0 and a spoofed macOS editor bundle id, Windows MUST confirm.
    verdict = asyncio.run(
        brain.gate.assess(
            ret_cmd,
            targets=plan["targets"],
            held=plan["held"],
            app="com.microsoft.word",
        )
    )
    assert verdict.action == "confirm"
    assert 'document "Text Editor"' in verdict.reason
    assert "Return may send" in verdict.reason
    assert "unknown" not in verdict.reason


def test_safety_gate_unknown_focus_still_confirms():
    brain = _make_brain(_make_table(), platform="windows")
    verdict = asyncio.run(brain.gate.assess(_cmd("press return"), targets=[]))
    assert verdict.action == "confirm"
    assert verdict.reason == "the focused element is unknown"
