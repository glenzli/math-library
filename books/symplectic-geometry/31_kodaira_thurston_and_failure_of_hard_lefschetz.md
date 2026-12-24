# 第三十一章　逐点楔乘没有核，为什么全局上同调还是会丢掉一个方向

上一章证明，在四维辛向量空间里，楔乘辛形式把一形式同构到三形式。于是一个非零的闭一形式在逐点楔乘后不可能处处为零。但上同调不只把零形式当零，还会把恰当形式都当零。这里构造一个紧四维辛流形：一个一形式的周期明确非零，而它与辛形式的楔积却恰好是某个全局二形式的外微分。障碍不在局部辛形式，而在这些局部数据怎样沿闭路拼接。

## 31.1 用一个剪切的周期识别做出紧流形

在 $\mathbb R^4$ 上用坐标 $(x,y,z,t)$，定义群乘法

$$
(x,y,z,t)(x',y',z',t')
=(x+x',y+y',z+z'+xy',t+t').
\tag{31.1}
$$

最后两坐标中，只有 $z$ 受前两个方向的交换影响。该群是单连通的二步幂零 Lie 群，整数坐标组成一个离散子群 $\Gamma$。取左商 $M=\Gamma\backslash G$。例如整数元 $(m,n,k,\ell)$ 左作用时，将 $x,y,t$ 分别平移 $m,n,\ell$，把 $z$ 变成 $z+k+my$；先将前三个独立周期坐标 $x,y,t$ 移入 $[0,1)$，再用 $k$ 调整 $z$。于是一个有界四维盒已经覆盖商空间；离散左平移自由且适当，所以得到紧光滑流形。这就是 Kodaira–Thurston 流形。

令

$$
a=dx,\qquad b=dy,\qquad c=dz-x\,dy,\qquad \tau=dt .
\tag{31.2}
$$

例如对任一左平移，若其第一坐标为 $m$，则 $dz$ 额外得到 $m\,dy$，正抵消 $x\,dy$ 的变化。故这些形式都左不变，也都下降到商。它们处处构成余标架，满足

$$
da=db=d\tau=0,\qquad dc=-a\wedge b.
$$

取 $\omega=a\wedge c+b\wedge\tau$。$a\wedge c$ 的微分由 $a\wedge a=0$ 消失，另外一项显然闭；而 $\omega^2=-2a\wedge b\wedge c\wedge\tau$ 不为零。因此 $(M,\omega)$ 是紧辛流形。

## 31.2 一个周期检出闭形式，一次外微分消掉它的乘积

**命题 31.1（上同调的 Lefschetz 失败）。** 映射

$$
L_\omega:H^1_{\mathrm{dR}}(M)\longrightarrow H^3_{\mathrm{dR}}(M),
\qquad [u]\longmapsto[\omega\wedge u]
$$

不是单射。

**证明。** 取 $a$。源中的路径 $s\mapsto(s,0,0,0)$，$0\le s\le1$，在商中是闭路（两端相差整数左平移），而其 $a$ 积分等于一。故 $[a]\ne0$。另一方面

$$
a\wedge\omega=a\wedge b\wedge\tau=-d(c\wedge\tau),
$$

所以 $L_\omega[a]=0$。整个反例不需要先知道其余上同调群。

必须区分两个层次：[线性 Lefschetz 定理](30_linear_lefschetz_strings_and_primitive_forms.md)从未失效；上式中的 $a\wedge\omega$ 是处处非零的三形式。它归零只是因为 $c\wedge\tau$ 在商上全局定义，并给出了一个原函数。逐点的楔乘逆映射没有自动把恰当形式送到恰当形式。

## 31.3 对照三个方向，算出全部核

为了进一步算全上同调，使用 Nomizu 定理作为标准输入：对单连通实幂零 Lie 群的紧格商，左不变形式复形的包含映射诱导全部实 de Rham 上同调同构。上面的群、格和紧商满足这个输入的假设；因此只须用 (31.2) 的外代数和微分计算。

在一次，闭不变形式是 $a,b,\tau$ 的线性组合，没有非零一次边界。在二次，$a\wedge b$ 恰当，$c\wedge\tau$ 不闭，另外四个基本二形式闭而非恰当。在三次，四个基本三形式都闭，惟一非零的边界方向是 $a\wedge b\wedge\tau$。于是

$$
\begin{aligned}
H^1(M)&=\operatorname{span}([a],[b],[\tau]),\\
H^2(M)&=\operatorname{span}([a\wedge c],[a\wedge\tau],[b\wedge c],[b\wedge\tau]),\\
H^3(M)&=\operatorname{span}([a\wedge b\wedge c],[a\wedge c\wedge\tau],[b\wedge c\wedge\tau]).
\end{aligned}
$$

因此 $L_\omega[b]=-[a\wedge b\wedge c]$，$L_\omega[\tau]=[a\wedge c\wedge\tau]$，整个核正是 $[a]$ 张成的一维线。这里两边 Betti 数同为三，维数没有暴露问题，只有实际的杯积才检出失败。

相比之下，在紧 Kähler 流形上，Hodge 理论和 Kähler 恒等式保证楔乘 Kähler 形式保持调和代表。由线性 Lefschetz 的单射性，限制在调和代表上依旧单射；再用 Poincaré 对偶使两边维数一致，就得到上同调的 Hard Lefschetz 性质。这个证明用的是额外的 Kähler 条件，而非任何闭辛形式自动拥有的性质。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 直接算出 (31.1) 中两个元素的交换子只在 $z$ 坐标变化。再验证 (31.2) 中的 $c$ 在整数左平移下不变。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 用不变形式复形求二次和三次的闭形式、恰当形式各有哪些方向，并写出对应 Betti 数。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 在上述 $H^1,H^3$ 基里写出 $L_\omega$ 的矩阵，求其秩与核。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 改取 $\omega'=a\wedge\tau+b\wedge c$。验证它也是辛形式，计算 $L_{\omega'}:H^1\to H^3$ 的核并与原核比较。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 对平直四环面 $T^4$ 的常系数辛形式 $\omega_0$，解释为什么 $L_{\omega_0}:H^1\to H^3$ 的确是同构，指出它与本章反例在微分复杂性上的区别。

</div>
