import Foundation
import Vision
import AppKit

for path in CommandLine.arguments.dropFirst() {
    let request = VNRecognizeTextRequest()
    request.recognitionLevel = .accurate
    request.usesLanguageCorrection = false
    request.recognitionLanguages = ["en-US"]
    do {
        let handler = VNImageRequestHandler(url: URL(fileURLWithPath: path))
        try handler.perform([request])
        let lines = (request.results ?? []).compactMap { $0.topCandidates(1).first?.string }
        let output = URL(fileURLWithPath: path).deletingPathExtension().appendingPathExtension("txt")
        try lines.joined(separator: "\n").write(to: output, atomically: true, encoding: .utf8)
        print(output.lastPathComponent)
    } catch {
        fputs("OCR failed: \(path): \(error)\n", stderr)
        exit(1)
    }
}
