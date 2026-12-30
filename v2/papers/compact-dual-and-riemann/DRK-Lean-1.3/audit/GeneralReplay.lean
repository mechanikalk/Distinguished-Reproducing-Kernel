import RecordReturn
import AuditCore

set_option maxHeartbeats 0
set_option maxRecDepth 20000

run_cmd ModularAudit.audit false
