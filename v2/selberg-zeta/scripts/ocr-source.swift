// Optional macOS helper. OCR is a reading aid, never a mathematical authority.
import Foundation
import Vision
import AppKit

for name in CommandLine.arguments.dropFirst() {
    let url = URL(fileURLWithPath: name)
    let request = VNRecognizeTextRequest()
    request.recognitionLevel = .accurate
    request.usesLanguageCorrection = false
    try VNImageRequestHandler(url: url).perform([request])
    print("\n=== \(url.lastPathComponent) ===\n")
    for result in request.results ?? [] {
        if let candidate = result.topCandidates(1).first { print(candidate.string) }
    }
}
