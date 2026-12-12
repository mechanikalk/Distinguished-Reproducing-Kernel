def witness_implementation_audit(rows):
    """Track actual witness code computation separately from semantic proof bridges."""
    by_name = {row["name"]: row for row in rows}
    native = "Drk.Logicality.NativeArithmetic."
    encoder = "Concise.ConstructiveEncoders."
    witness = "Concise.ConstructiveWitness."
    codes = {
        "Concise.CubicCertificate.certificateCode": {encoder + "encodeTraceProof",
            "Concise.CubicCertificate.certificate", "Concise.CubicCertificate.coefficientCertificates"},
        "Concise.ProductSolution.code": {encoder + "encodeTraceProof", "Concise.CubicCheckerBridge.proof"},
        "Concise.CompatibleCertificate.code": {encoder + "encodeTraceProof",
            "Concise.CompatibleCertificate.certificate", "Concise.CompatibleCertificate.atomCertificate"},
        "Concise.ProductSolution.jointCode": {"Concise.ProductSolution.code", "Concise.ProductSolution.jointCoreCertificate"},
        "Concise.IncidenceSolution.jointCode": {"Concise.ProductSolution.code", "Concise.IncidenceSolution.jointCoreCertificate"},
        "Concise.SignedIncidenceSolution.jointCode": {"Concise.ProductSolution.code", "Concise.SignedIncidenceSolution.jointCoreCertificate"},
        "Concise.FieldIncidenceSolution.jointCode": {"Concise.ProductSolution.code", "Concise.FieldIncidenceSolution.jointCoreCertificate"},
        "Concise.ProjectionSolution.code": {"Concise.ProductSolution.code", "Concise.ProjectionCoefficientCore.certificate"},
        "Concise.PowerCertificateSemantics.code": {"Concise.ProductSolution.code", "Concise.PowerCertificateCore.certificate"},
        "Concise.ProjectorCertificateSemantics.code": {"Concise.ProductSolution.code", "Concise.ProjectorCertificateCore.certificate"},
    }
    bridges = {
        witness + "decode_encoded": {encoder + "encodeTraceProof_eq",
            "Concise.ConstructiveCodecs.decodeTraceProof_eq", native + "decode_encodeTraceProof"},
        witness + "decode_children_encoded": {encoder + "encodeTraceChildren_eq",
            "Concise.ConstructiveCodecs.decodeTraceChildren_eq", native + "decode_encodeTraceChildren"},
        witness + "check_encoded": {witness + "decode_encoded",
            "Concise.ConstructiveCodecs.checkTraceProofCode", "Concise.ConstructiveTraceChecker.check"},
        witness + "accepted_encoded": {witness + "check_encoded", "Concise.ConstructiveTraceChecker.accepted_exactly"},
        witness + "legacy_accepts_encoded": {encoder + "encodeTraceProof_eq", native + "checkTraceProofCode_encode"},
        "Concise.CubicCertificate.certificateCode_eq_legacy": {encoder + "encodeTraceProof_eq", "Concise.CubicCertificate.certificateCode"},
        "Concise.ProductSolution.code_eq_legacy": {encoder + "encodeTraceProof_eq", "Concise.ProductSolution.code"},
        "Concise.CompatibleCertificate.code_eq_legacy": {encoder + "encodeTraceProof_eq", "Concise.CompatibleCertificate.code"},
    }
    consumers = {
        "Concise.SolutionMembership.supported_source_iff": {encoder + "encodeTraceProof",
            witness + "legacy_accepts_encoded", native + "traceSupported_complete",
            "Concise.SolutionMembership.proofMember_iff"},
        "Concise.CubicCertificate.certificateCode_accepted": {witness + "legacy_accepts_encoded",
            "Concise.CubicCertificate.certificate_infers"},
        "Concise.CubicCheckerBridge.certificateCode_accepted_from_core": {witness + "legacy_accepts_encoded",
            "Concise.CubicCheckerBridge.certificate_accepted_from_core"},
        "Concise.ProductSolution.code_accepted": {witness + "legacy_accepts_encoded",
            "Concise.CubicCheckerBridge.check_compatibility"},
        "Concise.CompatibleCertificate.generated_code_accepted_iff": {witness + "legacy_accepts_encoded",
            "Concise.CompatibleCertificate.certificate_infers"},
        "Concise.CompatibleCertificate.distributivity_accepted": {witness + "legacy_accepts_encoded",
            "Concise.CompatibleCertificate.certificate_infers"},
        "Concise.CompatibleCertificate.dual_distributivity_accepted": {witness + "legacy_accepts_encoded",
            "Concise.CompatibleCertificate.certificate_infers"},
    }
    forbidden_code = {native + name for name in (
        "encodeTraceProof", "encodeTraceChildren", "decodeTraceProof", "decodeTraceChildren",
        "decodeNProof", "decodeNFormula", "checkTraceProofCode", "checkTraceProof",
        "inferTraceProof", "checkTraceChildren", "inferNProof", "inferAProof",
        "checkClosed", "checkClosedNe", "NativeFormula", "numberFormula", "denoteA", "ArithmeticHolds")}
    direct_body = {name: {encoder + "encodeTraceProof"} for name in (
        "Concise.CubicCertificate.certificateCode", "Concise.ProductSolution.code",
        "Concise.CompatibleCertificate.code", "Concise.SolutionMembership.supported_source_iff")}
    result = {}
    for label, routes, forbidden, kind in (
            ("code_definitions", codes, forbidden_code, "definition"),
            ("equivalences", bridges, set(), "theorem"),
            ("witness_consumers", consumers, set(), "theorem")):
        reports = {}
        for endpoint, required in routes.items():
            unknown = ({endpoint} | required | forbidden) - by_name.keys()
            if unknown:
                raise AuditError(f"Unknown witness implementation configuration: {sorted(unknown)}")
            row = by_name[endpoint]
            if row["kind"] != kind or not row["axioms_audited"]:
                raise AuditError(f"Missing checked witness {kind}: {endpoint}")
            if (label == "code_definitions" and row["axioms"]) or not set(row["axioms"]) <= ALLOWED:
                raise AuditError(f"Unexpected witness axioms: {endpoint}: {row['axioms']}")
            body_required = direct_body.get(endpoint, set())
            if body_required - set(row["body_references"]):
                raise AuditError(f"Missing direct structural encoder use: {endpoint}")
            reached, pending = set(), [endpoint]
            while pending:
                name = pending.pop()
                if name in reached:
                    continue
                if name not in by_name:
                    raise AuditError(f"Missing witness dependency: {name}")
                reached.add(name)
                pending.extend(by_name[name]["type_references"])
                pending.extend(by_name[name]["body_references"])
            if required - reached or forbidden & reached:
                raise AuditError(f"Wrong witness route for {endpoint}: "
                                 f"missing={sorted(required-reached)}, forbidden={sorted(forbidden & reached)}")
            reports[endpoint] = {"local_dependency_count": len(reached),
                                 "required_present": sorted(required),
                                 "forbidden_absent": sorted(forbidden),
                                 "direct_body_required_present": sorted(body_required),
                                 "axioms": row["axioms"]}
        result[label] = reports
    result["scope"] = ("Actual certificate-code definitions use the structural encoder and have empty "
                       "axiom sets, with legacy Trace/list encoders and listed checking/semantic shortcuts excluded. Lower term/formula encoders remain. "
                       "Unconditional exact-code and encoded-checker equivalences preserve every tree/list. "
                       "The supported completeness proof directly chooses the structural code as its "
                       "existential witness; its original closed/supported/admitted scope is unchanged. "
                       "Compatibility and semantic proofs retain documented foundations. No claim of "
                       "empty axioms for completeness, soundness or full geometric membership.")
    return result

