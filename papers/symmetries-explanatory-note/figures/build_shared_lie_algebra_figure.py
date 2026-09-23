"""White-background publication exports of the compact-dual illustration.

The plane label is shorthand for a tangent slice in the common complexified
Lie-algebra setting. See shared-lie-algebra-caption.tex for the qualification.
"""

from pathlib import Path
import json
import math

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.patches import Circle
import numpy as np

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT.parent / 'visualizations/zeta-plane-data.json').read_text())
AZIMUTH, ELEVATION = -0.62, math.radians(28)
EXTENT, CAP = 2.8, 2 * math.atanh(.65)
CP, CH, REAL, IMAG, INK, NEUTRAL = '#34698f', '#b56832', '#3d806b', '#806398', '#252b31', '#838d96'
ca, sa, ce, se = math.cos(AZIMUTH), math.sin(AZIMUTH), math.cos(ELEVATION), math.sin(ELEVATION)
CAMERA = np.array([[ca, -sa, 0], [-se * sa, -se * ca, ce], [ce * sa, ce * ca, se]])


def camera(points):
    return np.asarray(points) @ CAMERA.T


def project(points):
    return camera(points)[..., :2]


def surface(kind, r, a):
    rho = np.sin(r) if kind == 'sphere' else np.sinh(r)
    z = np.cos(r) - 1 if kind == 'sphere' else np.cosh(r) - 1
    rho, a, z = np.broadcast_arrays(rho, a, z)
    return np.stack([rho * np.cos(a), rho * np.sin(a), z], axis=-1)


def lift(sign, x, y):
    u = x*x + y*y
    return np.stack([2*x/(1+sign*u), 2*y/(1+sign*u), -2*sign*u/(1+sign*u)], axis=-1)


def clipped_segment(a, b):
    if a is None or b is None:
        return None
    a, b = np.asarray(a), np.asarray(b)
    delta = b - a
    lo, hi = 0., 1.
    for k in range(2):
        if abs(delta[k]) < 1e-12:
            if abs(a[k]) > EXTENT:
                return None
        else:
            t0, t1 = sorted(((-EXTENT-a[k])/delta[k], (EXTENT-a[k])/delta[k]))
            lo, hi = max(lo, t0), min(hi, t1)
            if lo > hi:
                return None
    return np.array([a+lo*delta, a+hi*delta])


def build():
    plt.rcParams.update({'font.family': 'serif', 'font.serif': ['DejaVu Serif'],
                         'mathtext.fontset': 'dejavuserif', 'font.size': 11,
                         'pdf.fonttype': 42, 'svg.fonttype': 'none',
                         'savefig.facecolor': 'white', 'figure.facecolor': 'white'})
    fig, ax = plt.subplots(figsize=(8.4, 5.4))
    fig.subplots_adjust(left=.035, right=.965, bottom=.035, top=.975)
    ax.set_aspect('equal')
    ax.axis('off')
    corners = np.array([[-EXTENT,-EXTENT,0],[EXTENT,-EXTENT,0],
                        [EXTENT,EXTENT,0],[-EXTENT,EXTENT,0]])
    facets = [(corners, NEUTRAL, .035)]
    for kind, color, limit in [('sphere', CP, math.pi), ('hyperboloid', CH, CAP)]:
        for i in range(20):
            lo, hi = limit*i/20, limit*(i+1)/20
            for j in range(48):
                a, b = 2*math.pi*j/48, 2*math.pi*(j+1)/48
                facets.append((np.array([surface(kind,lo,a),surface(kind,hi,a),
                                         surface(kind,hi,b),surface(kind,lo,b)]), color, .055))
    facets.sort(key=lambda f: camera(f[0])[:,2].mean())
    ax.add_collection(PolyCollection([project(f[0]) for f in facets],
                                     facecolors=[matplotlib.colors.to_rgba(f[1],f[2]) for f in facets],
                                     edgecolors='none', zorder=1))

    def line(points, color, width=.55, alpha=1, style='-', zorder=3):
        p = project(points)
        ax.plot(p[:,0], p[:,1], color=color, linewidth=width, alpha=alpha,
                linestyle=style, solid_capstyle='round', zorder=zorder)

    line(np.vstack([corners,corners[0]]), NEUTRAL, .6, .65, zorder=2)
    for v in [-2,-1,0,1,2]:
        line([[v,-EXTENT,0],[v,EXTENT,0]], NEUTRAL, .35, .18, zorder=2)
        line([[-EXTENT,v,0],[EXTENT,v,0]], NEUTRAL, .35, .18, zorder=2)

    def sphere_line(points):
        normals = points + np.array([0,0,1])
        front = camera(normals)[:,2] >= 0
        for visibility, alpha, style in [(True,.75,'-'), (False,.25,(0,(2.5,3)))]:
            segments = [project(points[i:i+2]) for i in range(len(points)-1)
                        if front[i] == visibility]
            ax.add_collection(LineCollection(segments, colors=CP, linewidths=.48,
                                             alpha=alpha, linestyles=style, zorder=3))
    t = np.linspace(0,1,240)
    for j in range(1,8):
        sphere_line(surface('sphere',math.pi*j/8,2*math.pi*t))
    for j in range(12):
        sphere_line(surface('sphere',math.pi*t,2*math.pi*j/12))
    center = project([0,0,-1])
    ax.add_patch(Circle(center,1,facecolor='none',edgecolor=CP,linewidth=.75,alpha=.9,zorder=3))
    for j in range(1,7):
        line(surface('hyperboloid',CAP*j/6,2*math.pi*t), CH, .8 if j==6 else .48, .9 if j==6 else .6)
    for j in range(16):
        line(surface('hyperboloid',CAP*t,2*math.pi*j/16), CH, .48, .6)

    # Use exactly the same data and coordinate placement as the inline view.
    segments = {'real': [], 'imag': []}
    for curve in DATA['curves']:
        points = [None if p is None else [2*DATA['chart_scale']*p[0],2*DATA['chart_scale']*p[1],0]
                  for p in curve['points']]
        for a,b in zip(points,points[1:]):
            segment = clipped_segment(a,b)
            if segment is not None:
                segments[curve['family']].append(project(segment))
    for family,color in [('real',REAL),('imag',IMAG)]:
        ax.add_collection(LineCollection(segments[family],colors=color,linewidths=.34,
                                         alpha=.66,zorder=4))

    p, south = np.array([0,0,0]), np.array([0,0,-2])
    radius, direction = .45, math.pi-.3
    x,y = radius*math.cos(direction), radius*math.sin(direction)
    plane, sphere, hyper = np.array([2*x,2*y,0]), lift(1,x,y), lift(-1,x,y)
    line([south,hyper],INK,.75,.8,(0,(3,3)),zorder=5)
    line(lift(1,t*x,t*y),CP,1.4,zorder=6)
    line(lift(-1,t*x,t*y),CH,1.4,zorder=6)
    def label(text, point, offset=(0,0), align='left', size=11):
        q=project(point)
        ax.annotate(text,q,xytext=offset,textcoords='offset points',ha=align,va='center',
                     color=INK,fontsize=size,
                     bbox={'facecolor':'white','edgecolor':'none','alpha':.86,'pad':.5},zorder=9)

    for end,text,offset in [([1,0,0],r'$e_1$',(8,3)),([0,1,0],r'$e_2$',(8,-7))]:
        a,b=project(p),project(end)
        ax.plot([a[0],b[0]],[a[1],b[1]],color='white',linewidth=3.2,zorder=7)
        ax.annotate('',b,xytext=a,arrowprops={'arrowstyle':'-|>','color':INK,'lw':1.05,
                                            'shrinkA':0,'shrinkB':0,'mutation_scale':10},zorder=8)
        label(text,end,offset)
    for point,color,marker,size in [(p,INK,'o',17),(south,INK,'o',13),(plane,INK,'s',18),
                                    (sphere,CP,'o',27),(hyper,CH,'o',27)]:
        q=project(point)
        ax.scatter(*q,c=color,marker=marker,s=size,edgecolors='white',linewidths=.6,zorder=8)
    label(r'$p$',p,(-9,8),'right')
    label(r'$w$',plane,(-8,-2),'right')
    label(r'$S\, (\infty)$',south,(8,-6))
    label(r'$\mathbb{CP}^{1}$',[-1.2,0,-1.15],(-7,-2),'right',12)
    label(r'$\mathbb{CH}^{1}$',surface('hyperboloid',CAP,math.pi-AZIMUTH),(-5,10),'left',12)
    label('Shared Lie algebra',[2.4,0.8,0],(12,-15),'left',12)

    all_bounds = np.vstack([project(corners),project(surface('hyperboloid',CAP,2*math.pi*t)),
                            np.array([center+[-1,-1],center+[1,1]])])
    ax.set_xlim(all_bounds[:,0].min()-.3,all_bounds[:,0].max()+.55)
    ax.set_ylim(all_bounds[:,1].min()-.3,all_bounds[:,1].max()+.35)
    output = ROOT / 'shared-lie-algebra-white'
    for extension in ['pdf','svg','png']:
        options={'dpi':400} if extension=='png' else {}
        fig.savefig(output.with_suffix('.'+extension),facecolor='white',bbox_inches='tight',
                    pad_inches=.09,**options)
    plt.close(fig)
    print(f'Created white PDF, SVG and 400-dpi PNG from {len(DATA["curves"])} curves.')


if __name__ == '__main__':
    build()
