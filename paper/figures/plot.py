"""Cold positions and count errors on the valuation board."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def keep(n):
    return n == 0 or (n & -n).bit_length() % 2 == 1


def count(n):
    return sum(keep(i) for i in range(n))


fig, axes = plt.subplots(1, 3, figsize=(6.5, 1.69), dpi=360)
fig.subplots_adjust(left=.048, right=.982, bottom=.17, top=.795, wspace=.37)
blue, teal, rust = '#15364d', '#05736d', '#b04617'
x = list(range(65))
a, b, c = axes
for ax, title in zip(axes, ['Cold positions', 'One count', 'Both counts']):
    ax.set_title(title, fontsize=10, color=blue, weight='bold', pad=8)
    ax.spines[['top', 'right']].set_visible(False)
    ax.spines[['left', 'bottom']].set_color('#8898a2')
    ax.tick_params(labelsize=8.7, length=2, colors=blue)
    ax.grid(axis='y', color='#dee5ea', linewidth=.5)
    ax.set_axisbelow(True)
    ax.set_xticks([0, 32, 64])
    ax.set_xlim(-1, 65)
points = [i for i in x[:33] if keep(i)]
for xx, yy in [(points, [2*i for i in points]),
               ([2*i for i in points], points)]:
    a.plot(xx, yy, color=teal, linewidth=.65, marker='o', markersize=2.7)
a.set_yticks([0, 32, 64])
a.set_ylim(-1, 65)
a.set_aspect('equal')
b.plot(x, [count(i)-2*i/3 for i in x], color=rust, linewidth=.85)
c.plot(x, [count(i)+count((i+1)//2)-i for i in x], color=teal,
       linestyle='none', marker='o', markersize=1.7)
for ax, txt in [(b, r'$Q(t)-2t/3$'), (c, r'$Q(t)+Q(t/2)-t$')]:
    ax.set_yticks([0, 1, 2])
    ax.set_ylim(-.8, 2.3)
    ax.text(.5, .91, txt, ha='center', va='center',
            transform=ax.transAxes, fontsize=9, color=blue)
    ax.text(.5, .77, 'integer $t$', ha='center', va='center',
            transform=ax.transAxes, fontsize=8, color=blue)
fig.savefig(Path(__file__).with_name('strips.png'), facecolor='white')
