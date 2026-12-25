# SPDX-License-Identifier: AGPL-3.0-or-later
# Usage: python3 build-bank.py /path/to/freepats-checkout > bridge-bank.wav
# Needs NumPy and FFmpeg. Takes only the pinned, unprocessed CC0 notes in SOURCE.txt.
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import wave
import numpy as np

RATE, FRAMES = 22050, 33516  # 1.52 seconds, exact in the Web Audio player.
ROOTS = [(52,"E3_s3"),(55,"G3_s4"),(59,"B3_s5"),(61,"C#4_s5"),(64,"E4_s6"),(67,"G4_s6")]
raw = Path(sys.argv[1])
pins = json.loads(Path(__file__).with_name("input-blobs.json").read_text())
audio = []
for midi, stem in ROOTS:
    for suffix in ["01", "03"]:
        name = f"samples/bridge/{stem}_{suffix}.wav"
        ref = raw / name
        original = ref.read_bytes()
        blob = hashlib.sha1(f"blob {len(original)}\0".encode()+original).hexdigest()
        if blob != pins[name]:
            raise ValueError(f"Unexpected input {name}")
        pcm = subprocess.check_output(["ffmpeg", "-v", "error", "-i", str(ref), "-t","5","-ac", "1", "-ar", str(RATE), "-f", "f32le", "-"])
        x = np.frombuffer(pcm, dtype="<f4").astype(float)
        x -= np.median(x)
        n = 110
        peak = float(np.max(np.abs(x)))
        values = x[:len(x)//n*n].reshape(-1,n)
        rms = np.sqrt(np.mean(values**2,axis=1))
        onset = np.flatnonzero(rms>.065*peak)[0]*n
        start=max(0,onset-200)
        y=x[start:start+FRAMES].copy()
        if len(y)!=FRAMES: raise ValueError(f"Input is too short {name}")
        y-=np.mean(y)
        y*=.74/np.max(np.abs(y))
        y[:60]*=np.linspace(0,1,60)
        y[-390:]*=np.linspace(1,0,390)
        z=np.hanning(12000)*y[1800:13800]
        f=np.fft.rfftfreq(len(z),1/RATE)
        energy=np.abs(np.fft.rfft(z))
        expect=440*2**((midi-69)/12)
        subset=(f>expect*.9)&(f<expect*1.1)
        measured=f[np.flatnonzero(subset)[np.argmax(energy[subset])]]
        if abs(measured-expect)>expect*.035: raise ValueError(f"Unexpected pitch {name} ({measured} Hz)")
        print(f"{name}: {measured:.1f} Hz, onset {onset/RATE:.3f}s",file=sys.stderr)
        audio.append(np.round(y*32767).astype("<i2").tobytes())
with wave.open(sys.stdout.buffer,"wb") as out:
    out.setnchannels(1);out.setsampwidth(2);out.setframerate(RATE);out.writeframes(b"".join(audio))
