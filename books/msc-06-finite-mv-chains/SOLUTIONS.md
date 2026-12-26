# 习题解答

## 第一章

<div data-mb-solution="mvchain-sol-1-1" data-mb-for="mvchain-1-1">

**1.1** $x+y=7/6$，所以 $x\oplus y=1$、$x\odot y=1/6$。$x-y=1/6>0$，所以 $x\ominus y=1/6$。$\neg x\oplus y=1/3+1/2=5/6$，未饱和。最后 $(x\ominus y)\oplus y=1/6+1/2=2/3$，确为二者最大值。

</div>

<div data-mb-solution="mvchain-sol-1-2" data-mb-for="mvchain-1-2">

**1.2** $(5/9)\ominus(2/9)=3/9$，再减去 $2/9$ 得 $1/9$。重复截断和给从零到一的全部九分刻度。原数本就属于封闭子代数 $\mathrm L_9$，因此生成过程也不会走出它。两方向合起来得到恰为 $\mathrm L_9$。

</div>

<div data-mb-solution="mvchain-sol-1-3" data-mb-for="mvchain-1-3">

**1.3** 令 $l=\operatorname{lcm}(m,n)$。给定两值均在 $\mathrm L_l$ 中，故生成的子代数有限并包含于 $\mathrm L_l$；由定理 1.2 它为 $\mathrm L_d$ 且 $d\mid l$。如果 $p/m$ 以最简分母表示且等于 $k/d$，则 $pd=km$；由 $\gcd(p,m)=1$ 得 $m\mid d$。另一值给 $n\mid d$，所以 $l\mid d$，两方向得 $d=l$。若一值为零或一，分母一整除任何 $d$；两值都在边界时 $l=1$，生成的确是 $\{0,1\}$。

</div>

<div data-mb-solution="mvchain-sol-1-4" data-mb-for="mvchain-1-4">

**1.4** 不妨 $x<y$。因为 $\ominus$ 是两运算的复合，相容性给 $y\ominus x\sim x\ominus x=0$，左侧为正。把它重复做足够多次截断和得 $1\sim0$。任取 $t$，交也是两运算的复合，故 $t=t\wedge1\sim t\wedge0=0$；任意两个元素都由传递性等同。

</div>

<div data-mb-solution="mvchain-sol-1-5" data-mb-for="mvchain-1-5">

**1.5** $3\mid9$，所以由命题 1.3 唯一同态是每一点保持数值的包含；$4\nmid6$，所以另一方向无同态。对 $s$ 有 $s(0)=0$。分别算 $s(x\oplus y)=\min(1,2(x+y))$ 与 $s(x)\oplus s(y)$，若有 $2x$ 或 $2y$ 达到一就都为一，否则后者将 $2x+2y$ 截断，也等于前者。取 $x=1/2$，$s(\neg x)=1$，但 $\neg s(x)=0$，故不保补值。

</div>

## 第二章

<div data-mb-solution="mvchain-sol-2-1" data-mb-for="mvchain-2-1">

**2.1** 一个块时 $d$ 整除 $\gcd(3,6)=3$，可取 $1,3$，共两种。两个单点块时分别可取 $d_1\in\{1,3\}$、$d_2\in\{1,2,3,6\}$，共八种。一个块的集合中两坐标永远相等，两个单点块的集合都含 $(1,0)$，故无重叠，总数为十。

</div>

<div data-mb-solution="mvchain-sol-2-2" data-mb-for="mvchain-2-2">

**2.2** 两个生成元的第一、第二坐标均相等，所以任意生成项也相等。$y$ 为二值掩码，分开 $\{1,2\}$ 与 $\{3\}$；故正好这两块。每一坐标都含初始 $1/3$，其投影至少含 $\mathrm L_3$，同时所有初始坐标值在有效子链 $\mathrm L_3$，坐标运算仍封闭于其中。故分母同为三；定理 2.3 给 $4^2=16$ 个元素。这个封闭性解释了为什么所在母直积允许的 $1/6$ 不会由生成元产生。

</div>

<div data-mb-solution="mvchain-sol-2-3" data-mb-for="mvchain-2-3">

**2.3** 同一块时，引理 2.2 直接给等价关系相同。不同块时用全零向量 $0$ 与 $e_C$，其中 $C$ 为含 $i$ 而不含 $j$ 的块。它们第 $j$ 坐标均为零，而第 $i$ 坐标分别为零与一，所以只在 $\ker\pi_j$ 中等价。

</div>

<div data-mb-solution="mvchain-sol-2-4" data-mb-for="mvchain-2-4">

**2.4** 满投影要求含 $i$ 的块有分母 $n_i$。在同一条链的三次直积中，任意分划都有唯一这种取法；三个点的分划有一个全块、三种「二加一」、一个全单点，故五个。若三个分母两两不同，则满投影条件不允许任何两坐标合在同一块，只剩全单点分划，三分母取到母链上限，恰是整个直积。

</div>

<div data-mb-solution="mvchain-sol-2-5" data-mb-for="mvchain-2-5">

**2.5** 约束 $x_1=x_2$ 与 $x_2=x_3$ 联合逼出三列相等，其共同值同时属于 $\mathrm L_2$、$\mathrm L_3$、$\mathrm L_6$，交为 $\mathrm L_1$。故只得到 $(0,0,0),(1,1,1)$。一般，取两分划任一块内的成对相等关系并做传递闭包；每个新块的共同值须属于两分划中落在该块的所有旧子链。有限子链的交确为分母最大公因数所给的链：一个最简分母为 $q$ 的有理值属于 $\mathrm L_d$ 当且仅当 $q\mid d$。因此新块分母为所涉旧分母的最大公因数；这些条件反过来也满足两组旧约束。

</div>
