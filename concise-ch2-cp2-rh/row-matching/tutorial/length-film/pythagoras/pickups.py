"""Cut the pickups into the master takes. All times are original WAV seconds."""
import array
import math
import sys
import wave
from assemble import BUILD, HZ, decode, block_levels

TAKES = BUILD / 'takes'
def save(n,*pieces):
    # Match speech levels before the main pass does inter-scene gain.
    samples = array.array('h')
    for source,start,end in pieces:
        raw = decode(TAKES / (source+'.wav'))
        levels=sorted(block_levels(raw))
        loud=levels[int(.93*len(levels))]
        x=raw[round(start*HZ):round(end*HZ) if end else None]
        gain=min(1150/loud,28600/max(max(x),-min(x)))
        fade=round(.005*HZ)
        for i in range(fade):
            amp=.5-.5*math.cos(i*math.pi/fade)
            x[i]=round(amp*x[i])
            x[-1-i]=round(amp*x[-1-i])
        samples.extend(round(value*gain) for value in x)
    if sys.byteorder=='big':
        samples.byteswap()
    with wave.open(str(TAKES / f'mix{n:02}.wav'),'wb') as out:
        out.setparams((1,2,HZ,0,'NONE',''))
        out.writeframes(samples.tobytes())

if __name__=='__main__':
    # Keep the same spoken name A in the two consecutive scenes.
    save(10, ('take10',0,8.80),('take09',21.041,21.472),('take10',10.075,None))
    save(12, ('take12',0,3.93),('edit12',.105,2.13),('take12',9.7,None))
    save(15, ('take15',0,13.55),('edit15',1.22,None))
    save(16, ('take16',0,17.41),('edit16',.112,None))
    save(18, ('edit18',0,12.611),('take19',.638,.926),('edit18',13.005,None))
    save(22, ('edit22',.08,3.704),('take22',2.012,3.8),('take22',6.83,None))
    save(26, ('edit26',.08,7.05),('take26',10.02,None))
    save(29, ('take29',0,2.888),('take12',16.971,18.43),('take29',4.98,None))
