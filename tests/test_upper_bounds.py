#!/usr/bin/env python3
"""
tests/test_upper_bounds.py --
  End-to-end zero-shared-code verification & negative tamper suite for
  ramsey-vdw-upper-bounds.
"""
from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_all_upper_bounds as verifier  # noqa: E402


def _copy_certs_to_tmp(tmp_path: Path) -> Path:
    dst = tmp_path / "certificates"
    shutil.copytree(ROOT / "certificates", dst)
    return dst


def test_full_certificates_pass():
    stats = verifier.verify_all(ROOT)
    assert stats["manifest_files"] >= 55
    assert stats["ramsey"]["two_col_r57"] == 137
    assert stats["ramsey"]["two_col_r67"] == 288
    assert stats["ramsey"]["r335_k56"] == 56
    assert stats["r46_frontier"]["r46_ub_tau3_verified"] == 41
    assert stats["r46_frontier"]["exoo_37_unique_verified"] == 37
    assert stats["r46_frontier"]["k36_min_conflicts"] <= 12
    assert stats["flag_sdp_targets"] == 10
    assert stats["ramsey_turan_dag_checks"] == 390
    assert stats["flag_5vertex_sos_targets"] == 9
    assert stats["potts_rado"]["T6_twosided"] == 345668
    assert stats["potts_rado"]["T7_twosided"] == 88107
    assert stats["potts_rado"]["T7_cubes"] >= 25
    assert stats["gallai_1d"]["sos_patterns"] == 8
    assert stats["gallai_1d"]["min_N_sos_patterns"] == 8
    assert stats["gallai_1d"]["maxcut_patterns"] == 8
    assert stats["zerotv_patterns"] == 10
    assert stats["fused_sos_pullbacks"]["fused_sos"] == 11
    assert stats["fused_sos_pullbacks"]["pullback_checks"] >= 8
    assert stats["offdiag_vdw"]["drup_proofs"] >= 9
    assert stats["offdiag_vdw"]["collision_deficits"] >= 9
    assert stats["offdiag_vdw"]["r3_70_files"] >= 40
    assert stats["offdiag_vdw"]["high_r_exact"] == 3
    assert stats["offdiag_vdw"]["high_r_intervals"] >= 1


def test_tamper_manifest_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_RADO_GALLAI_FRAMES.json"
    p.write_text(p.read_text(encoding="utf-8") + " ", encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_manifest(certs)


def test_tamper_ramsey_farkas_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "ramsey" / "CERT_RAMSEY_TRACK_B.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    for rec in data["results"]:
        if rec["method"] in ("L1_LP", "L2_LP") and rec["parent_farkas"].get("y_ub_int"):
            rec["parent_farkas"]["y_ub_int"][0] = "-1"
            break
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_ramsey_all(certs / "ramsey")


def test_tamper_flag_sdp_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "ramsey" / "CERT_FLAG_BLOWUP_SDP.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    old = int(data["results"][0]["type_certs"][0]["L_int"][0][0])
    data["results"][0]["type_certs"][0]["L_int"][0][0] = str(old + 10_000_000)
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_flag_blowup_sdp(certs / "ramsey")


def test_tamper_1d_sos_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_1D_GALLAI_PARITY_SOS.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    data["parity_sos_certs"][0]["q_ints"][0] = "999999999999"
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_1d_gallai_sos_and_sdp(certs / "vdw")


def test_tamper_maxcut_sdp_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_1D_GALLAI_MAXCUT_SDP.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    old = int(data["maxcut_sdp_certs"][0]["cyclic_maxcut_sdp"]["L_int"][0][0])
    data["maxcut_sdp_certs"][0]["cyclic_maxcut_sdp"]["L_int"][0][0] = str(old + 12345)
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_1d_gallai_sos_and_sdp(certs / "vdw")


def _truncate_before_empty_clause(lines: list[str]) -> str:
    """Drop the first derived empty clause and any trailing cleanup lines."""
    idx = next(i for i, ln in enumerate(lines) if ln.strip() == "0")
    return "\n".join(lines[:idx]) + "\n"


def test_tamper_drup_proof_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    drup = certs / "vdw" / "T6_twosided_ge2.drup"
    lines = drup.read_text(encoding="utf-8").splitlines()
    drup.write_text(_truncate_before_empty_clause(lines), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_twosided_potts_and_rado(certs / "vdw")

    drup2 = certs / "vdw" / "offdiag_r2_N9.drup"
    lines2 = drup2.read_text(encoding="utf-8").splitlines()
    drup2.write_text(_truncate_before_empty_clause(lines2), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_offdiag_vdw(certs / "vdw")


def test_tamper_t7_cube_split_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_TWOSIDED_POTTS_SOS.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    # Truncate one T7 cube DRUP file -> rejected
    cube0_name = data["T7"]["cube_proofs"][0]["drup_file"]
    cube0 = certs / "vdw" / cube0_name
    clines = cube0.read_text(encoding="utf-8").splitlines()
    cube0.write_text(_truncate_before_empty_clause(clines), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_twosided_potts_and_rado(certs / "vdw")

    # Dropping a cube from cube_proofs breaks exhaustive canonical tree cover -> rejected
    certs2 = _copy_certs_to_tmp(tmp_path / "c2")
    p2 = certs2 / "vdw" / "CERT_TWOSIDED_POTTS_SOS.json"
    data2 = json.loads(p2.read_text(encoding="utf-8"))
    data2["T7"]["cube_proofs"].pop()
    data2["T7"]["num_cubes"] = len(data2["T7"]["cube_proofs"])
    p2.write_text(json.dumps(data2), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_twosided_potts_and_rado(certs2 / "vdw")


def test_tamper_zerotv_cholesky_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_1D_ZEROTV_CHOLESKY_SDP.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    old = int(data["zerotv_sdp_certs"][0]["L_band"][0][0])
    data["zerotv_sdp_certs"][0]["L_band"][0][0] = str(old + 123456)
    p.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_zerotv_cholesky_sdp(certs / "vdw")


def test_tamper_r3_cube_or_drup_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_OFFDIAG_VDW.json"
    data = json.loads(p.read_text(encoding="utf-8"))

    # 1. Truncate monolithic r_3(50) <= 16 DRUP -> rejected
    d50 = certs / "vdw" / data["r3_50_refcut_cert"]["drup_file"]
    d50.write_text(_truncate_before_empty_clause(d50.read_text(encoding="utf-8").splitlines()), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_offdiag_vdw(certs / "vdw")

    # 2. Drop a pair case from r_3(70) <= 20 4-block decomposition -> rejected
    certs2 = _copy_certs_to_tmp(tmp_path / "r3c2")
    p2 = certs2 / "vdw" / "CERT_OFFDIAG_VDW.json"
    data2 = json.loads(p2.read_text(encoding="utf-8"))
    data2["r3_70_block_cert"]["pair_cases"].pop()
    data2["r3_70_block_cert"]["num_pair_cases"] -= 1
    p2.write_text(json.dumps(data2), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_offdiag_vdw(certs2 / "vdw")


def test_tamper_r46_frontier_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "ramsey" / "CERT_R46_FRONTIER.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    data["best_k36_near_witness"]["total_conflicts"] = 0
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_r46_frontier(certs / "ramsey")


def test_tamper_ramsey_turan_dag_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "ramsey" / "CERT_RAMSEY_TURAN_DAG.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    mutated = False
    for rec in data["track_b"]["results"]:
        if rec["method"] in ("L1_Turan_Farkas", "L2_Turan_Farkas_DAG", "L3_Turan_Farkas_DAG"):
            rec["certified_ub"] = int(rec["certified_ub"]) - 1
            mutated = True
            break
    assert mutated, "No Turan Farkas record found to tamper"
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_ramsey_turan_dag(certs / "ramsey")


def test_tamper_flag_5vertex_sos_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "ramsey" / "CERT_FLAG_5VERTEX_OVERLAP_SOS.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    first_key = next(iter(data["certificates"]))
    data["certificates"][first_key]["exact_worst_payoff_num"] = "0"
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_flag_5vertex_overlap_sos(certs / "ramsey")


def test_tamper_fused_sos_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_FUSED_SOS_AND_3DCUBE_PULLBACK.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    data["fused_cepstral_sos_certificates"]["W33_012"]["q_int"][0] = 999999999
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_fused_sos_and_3dcube_pullback(certs / "vdw", check_drups=False)


def test_tamper_g0128_cube_cover_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_FUSED_SOS_AND_3DCUBE_PULLBACK.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    rec = data["fused_cepstral_sos_certificates"]["G2_0128"]
    gm = [g for g in rec["gadgets"] if g["kind"] == "sat_win"][0]
    cubes = list(gm["cube_proofs"][:-1])
    with pytest.raises(AssertionError):
        verifier._verify_zerotv_gadget_and_drup(
            vdw_dir=certs / "vdw",
            ncol=2,
            S=tuple(rec["S"]),
            m=int(gm["m"]),
            smax=int(gm["smax"]),
            b_forced=int(gm["b_forced"]),
            sharp_witness=gm["sharp_witness"],
            pivots_used=gm["pivots_used"],
            cube_proofs=cubes,
            expected_rup_steps=int(gm["rup_steps"]),
            check_drups=True,
        )


def test_tamper_4term_rado_pullback_tuple_rejected(tmp_path: Path):
    certs = _copy_certs_to_tmp(tmp_path)
    p = certs / "vdw" / "CERT_FUSED_SOS_AND_3DCUBE_PULLBACK.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    # Mutate pullback_tuple [0, 1, 5, 2] to non-solution [0, 3, 2, 1] -> must raise AssertionError
    data["simplex_to_cube_and_rado_pullbacks"]["rado_4term_2color_pullbacks"][0]["pullback_tuple"] = [0, 3, 2, 1]
    p.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(AssertionError):
        verifier.verify_fused_sos_and_3dcube_pullback(certs / "vdw", check_drups=False)
