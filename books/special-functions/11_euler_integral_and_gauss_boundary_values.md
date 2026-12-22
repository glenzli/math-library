# 第十一章　用 Beta 积分判断超几何函数在端点的去向

在 $z=0$ 附近，超几何函数的系数容易算；走近 $z=1$ 时，越来越多项同时重要，递推反而不容易告诉我们函数会不会变大。把每个系数中的一部分看成 Beta 权的矩，整条级数可以装进一个实积分。积分的上端随后给出三个不同的答案：有限值、对数发散，或幂次发散。

## 11.1 把每个系数变成一个矩

本章设 $a,b,c\in\mathbb R$ 且 $c>b>0$。由第二章的 Beta 关系，记 $N_{b,c}=1/B(b,c-b)=\Gamma(c)/[\Gamma(b)\Gamma(c-b)]$，则
$$
N_{b,c}\int_0^1 t^n t^{b-1}(1-t)^{c-b-1}\,dt=\frac{(b)_n}{(c)_n}.
$$
因此 $F(a,b;c;z)$ 在 $-1<z<1$ 的级数可以写为 Euler 积分
$$
F(a,b;c;z)=N_{b,c}\int_0^1
 t^{b-1}(1-t)^{c-b-1}(1-zt)^{-a}\,dt .
\tag{11.1}
$$
确实，在 $|z|<1$ 时二项级数 $(1-zt)^{-a}=\sum_{n\ge0}(a)_n(zt)^n/n!$ 对 $0\le t\le1$ 绝对一致收敛，可与可积的 Beta 权一起逐项积分。对任意实数 $z<1$，$1-zt$ 在 $[0,1]$ 有正下界，所以右侧定义良好，以下用它作为同一函数的实解析延拓。若固定 $z_0<1$，将幂核拆成
$$
(1-z_0t)^{-a}\left(1-\frac{(z-z_0)t}{1-z_0t}\right)^{-a} ,
$$
在足够小的 $z-z_0$ 区间，二项级数再次一致收敛，证明了实解析性。所取的是标准 $F$ 的归一化；[NIST DLMF §15.6](https://dlmf.nist.gov/15.6) 中粗体 $\mathbf F$ 表示 $F/\Gamma(c)$，比较积分前因子时必须计入这一差别。

**命题 11.1（两次换元，两种改写）。** 在本章参数条件下，对任意 $z<1$ 有
$$
\begin{aligned}
F(a,b;c;z)&=(1-z)^{-a}F\!\left(a,c-b;c;\frac{z}{z-1}\right),\\
F(a,b;c;z)&=(1-z)^{c-a-b}F(c-a,c-b;c;z).
\end{aligned}
\tag{11.2}
$$

**证明。** 第一个恒等式在 (11.1) 中置 $t=1-s$，将 $1-zt$ 改写为 $(1-z)(1-sz/(z-1))$ 即得；新自变量仍小于一。第二个置 $s=(1-t)/(1-zt)$，把 $t$ 从零到一对应到 $s$ 从一到零。反解给 $t=(1-s)/(1-zs)$、$1-t=s(1-z)/(1-zs)$、$1-zt=(1-z)/(1-zs)$，而 $|dt/ds|=(1-z)/(1-zs)^2$。将各因子合并，留下常数 $(1-z)^{c-a-b}$ 与权 $s^{c-b-1}(1-s)^{b-1}(1-zs)^{-(c-a)}$。交换两个 Beta 参数不改变归一化常数，故是第二个式子。这两条分别是 Pfaff 与 Euler 变换；可与 [NIST DLMF §15.8](https://dlmf.nist.gov/15.8) 比较。

## 11.2 端点的三种大小

**定理 11.2（Gauss 值与发散阶）。** 在本章参数条件下，写 $\Delta=c-a-b$。当 $z\uparrow1$ 时有
$$
\begin{array}{ll}
\Delta>0:&
F(a,b;c;1)=\dfrac{\Gamma(c)\Gamma(\Delta)}{\Gamma(c-a)\Gamma(c-b)},\\[6pt]
\Delta=0:&
F(a,b;c;z)=N_{b,c}\log\dfrac1{1-z}+O(1),\\[6pt]
\Delta<0:&
F(a,b;c;z)\sim
\dfrac{\Gamma(c)\Gamma(-\Delta)}{\Gamma(a)\Gamma(b)}(1-z)^\Delta .
\end{array}
\tag{11.3}
$$
第一行也是原幂级数在 $1$ 的和值，第三行的 $\sim$ 表示两边的比值趋于一。

**证明。** 若 $\Delta>0$，对 $0\le z<1$，$a\ge0$ 时幂核被 $(1-t)^{-a}$ 控制，合并 Beta 权后在 $t=1$ 的指数为 $\Delta-1>-1$；$a<0$ 时幂核不超过一。支配收敛给出极限 $N_{b,c}B(b,\Delta)$，化简即第一行，这就是 [Gauss 求和公式](https://dlmf.nist.gov/15.4.E20)。要把它识别为级数本身的和值，注意原系数在充分大的阶数后符号恒定（或终止）：只有 $(a)_n$ 可能变号，而新增因子 $a+n$ 最终恒正。去掉有限项后对系数绝对值使用单调收敛，有限端点极限便推出尾级数绝对收敛且和相符。

若 $\Delta<0$，对 (11.2) 中第二式右侧的超几何函数先用第一行；它的参数改成 $a'=c-a,b'=c-b$，此时 $c>b'>0$，新差量为 $-\Delta>0$。其有限极限是 $\Gamma(c)\Gamma(-\Delta)/[\Gamma(a)\Gamma(b)]$，为正，乘回 $(1-z)^\Delta$ 便得到渐近式。

最后令 $\Delta=0$，即 $a=c-b>0$，写 $\varepsilon=1-z$、$s=1-t$。在 $0<s<1/2$，积分核可写成
$$
\frac{s^{a-1}}{(\varepsilon+s)^a}
 (1-s)^{b-1}\left(1-\frac{\varepsilon s}{\varepsilon+s}\right)^{-a}.
$$
后两个因子的积为 $1+O(s+\varepsilon)$，常数只依参数。以对照核 $s^{a-1}/(\varepsilon+s)^a$ 计，这个误差的积分有界：在 $0<s<\varepsilon$，对照核积分不超过 $1/a$；在 $\varepsilon\le s\le1/2$，对照核不超过 $1/s$，而 $(s+\varepsilon)/s\le 2$。又因
$$
0\le \frac1s-\frac{s^{a-1}}{(\varepsilon+s)^a}
\le \frac{a\varepsilon}{s^2}\qquad(s\ge\varepsilon)
$$
（对 $(1+x)^{-a}$ 用均值定理），从 $\varepsilon$ 到 $1/2$ 用 $1/s$ 替换对照核只改变有界量，所以整段积分为 $\log(1/\varepsilon)+O(1)$。另一段 $1/2\le s<1$ 在 $z\uparrow1$ 时由可积的 Beta 型权一致控制，积分有界。乘回 $N_{b,c}$ 得第二行。边界产生对数，并不是把第一行的 Gamma 表达式在 $\Delta=0$ 机械代入。

**例 11.3（一个能手算的对数）。** 取 $a=1,b=1/2,c=3/2$。在 (11.1) 中令 $t=u^2$，得到
$$
F(1,\tfrac12;\tfrac32;z)=\int_0^1\frac{du}{1-zu^2}
=\frac{\log((1+\sqrt z)/(1-\sqrt z))}{2\sqrt z}\qquad(0<z<1).
$$
由 $1-\sqrt z=(1-z)/(1+\sqrt z)$，读出对数项系数 $1/2=N_{1/2,3/2}$，与第二行相符。这个临界参数确实既没有有限边界值，也没有纯负幂型的发散。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 直接用积分算 $F(1,1;2;-1)$，再用 Pfaff 变换与第十章练习 10.1 验算。为什么不能在 $z=-1$ 处直接援引第十章的开圆盘收敛结论？

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 求 $F(1,2;4;1)$。利用练习 10.5 和定理 11.2，推导其导数在 $z\uparrow1$ 的主导项，并判断该函数连续延伸到 $1$ 后有无有限左导数。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 用 Euler 变换把 $F(3,1;2;z)$ 化成一项有理函数，再独立用定理 11.2 算端点的幂次与系数。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 从 Euler 积分求 $F(-1/2,1;2;z)$（实 $z<1$），包括 $z=0$ 的值；对照 Gauss 公式核实 $z\uparrow1$ 的有限极限。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 固定 $a\in\mathbb R,b>0,z<1$。Euler 积分不能在 $c=b$ 原样使用。证明从 $c=b+\eta$、$\eta\downarrow0$ 取极限仍得到 $(1-z)^{-a}$；在 $-1<z<1$ 上再用 (10.1) 核验。提示：把归一化 Beta 权当作概率密度，先计算 $1-t$ 的平均值。

</div>
