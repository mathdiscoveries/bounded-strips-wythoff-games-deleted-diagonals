"""Check the valuation example by directly counting the retained labels."""
from ouropen_emit import Emitter


def retained(n):
    while n and n % 4 == 0:
        n //= 4
    return n == 0 or n % 2 == 1


out = Emitter()
x = 0
for j in range(1, 8):
    x = 4 * x + 1
    count = sum(retained(i) for i in range(x + 1))
    assert 3 * count - 2 * (x + 1) == j + 1
out.emit('samplecount', count)
out.emit('samplecut', x + 1)
out.save()
