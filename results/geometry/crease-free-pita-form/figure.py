"""Optional illustration for crease-free-pita-proof.md; not a proof certificate.

Creates pita-form.pdf and pita-form.svg. Requires numpy, scipy, matplotlib.
"""
import numpy as np
from scipy.integrate import cumulative_simpson, simpson
from scipy.optimize import brentq
from scipy.special import expit
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection


def data(n=8192):
    s = np.linspace(0.0, 2.0, n + 1)
    block = np.minimum(s.astype(int), 1)
    t = s - block
    phi = np.zeros_like(s)
    interior = (0 < t) & (t < 1)
    phi[t == 1] = np.pi
    phi[interior] = np.pi * expit(1 / (1 - t[interior]) - 1 / t[interior])
    phi += np.pi * block
    u = np.column_stack((-np.sin(phi), np.cos(phi)))
    b = cumulative_simpson(u, x=s, axis=0, initial=0.0)
    # The exact endpoint is zero by central symmetry.
    b[-1] = 0
    A = s - np.sum(b * u, axis=1)
    B = b[:, 0] * u[:, 1] - b[:, 1] * u[:, 0]

    def polar(a):
        rho = np.sqrt(np.sum(b * b, axis=1) + (a * s) ** 2)
        cross = np.hypot(a * A, np.hypot(1, a) * B)
        dtheta = np.divide(cross, rho * rho, out=np.zeros_like(s), where=(rho > 0))
        return rho, dtheta

    def error(a):
        _, dtheta = polar(a)
        return simpson(dtheta, x=s) + np.arctan(1 / a) - np.pi

    a = brentq(error, 0.2, 1.5)
    rho, dtheta = polar(a)
    theta = cumulative_simpson(dtheta, x=s, initial=0.0)
    lower = np.column_stack((rho * np.cos(theta - theta[-1]), rho * np.sin(theta - theta[-1])))
    upper = np.array((2 * a, 0)) - lower
    spatial = np.column_stack((b, a * s))
    return a, lower, upper, spatial


def illustrate():
    a, lower, upper, seam = data()
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'pdf.fonttype': 42, 'svg.fonttype': 'none'})
    navy, violet, gold, gray = '#12375A', '#6338A0', '#C75E16', '#7D8996'
    fig = plt.figure(figsize=(9.4, 4.3), layout='constrained')
    net = fig.add_subplot(121)
    body = fig.add_subplot(122, projection='3d', computed_zorder=False)
    net.fill(np.r_[lower[:, 0], 0], np.r_[lower[:, 1], 0], color=navy, alpha=0.12)
    net.fill(np.r_[upper[:, 0], 2 * a], np.r_[upper[:, 1], 0], color=violet, alpha=0.14)
    net.plot(lower[:, 0], lower[:, 1], color=navy, lw=2)
    net.plot(upper[:, 0], upper[:, 1], color=violet, lw=2)
    net.plot([0, 2 * a], [0, 0], '--', color=gray, lw=1.4)
    net.scatter([0, 2 * a], [0, 0], color=gold, zorder=4, s=20)
    net.annotate('$P$', (0, 0), xytext=(-12, 9), textcoords='offset points', fontsize=12)
    net.annotate('$Q$', (2 * a, 0), xytext=(7, -13), textcoords='offset points', fontsize=12)
    net.set_aspect('equal')
    net.set_axis_off()
    net.set_title('Convex sheet before gluing', fontsize=12, weight='bold')

    view = seam[::64]
    p, q = seam[0], seam[-1]
    for apex, color, alpha in [(p, navy, .28), (q, violet, .31)]:
        triangles = [[apex, left, right] for left, right in zip(view[:-1], view[1:])]
        body.add_collection3d(Poly3DCollection(triangles, facecolors=color, edgecolors='none',
                                               alpha=alpha, zorder=1))
    body.plot(*seam.T, color=gold, lw=2.1, zorder=5, label='Seam')
    body.plot(*np.stack((p, q)).T, color=gray, ls='--', lw=1.5, zorder=4)
    body.scatter(*np.stack((p, q)).T, color=gold, s=16, depthshade=False, zorder=6)
    body.text(*p, ' P', zorder=7)
    body.text(*q, ' Q', zorder=7)
    body.set(xlim=(min(seam[:, 0])-.05,.08), ylim=(min(seam[:, 1])-.05,max(seam[:, 1])+.05),
             zlim=(-.04,2*a+.065))
    body.set_box_aspect((np.ptp(seam[:,0])+.13, np.ptp(seam[:,1])+.10, 2*a+.105))
    body.set_axis_off()
    body.view_init(elev=17, azim=-34)
    body.set_title('Folded convex body', fontsize=12, weight='bold')
    fig.savefig('pita-form.pdf', bbox_inches='tight')
    fig.savefig('pita-form.svg', bbox_inches='tight')
    print(f'Illustrative pitch: a ≈ {a:.10f}')


if __name__ == '__main__':
    illustrate()

