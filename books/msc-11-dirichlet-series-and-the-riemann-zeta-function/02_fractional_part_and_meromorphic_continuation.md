# 第二章　用小数部积分越过级数的绝对收敛边界

取 $s$ 为略大于 $1$ 的实数时，$\sum_{n\ge1}n^{-s}$ 的和会随着 $s$ 接近 $1$ 而增大。把它与积分 $\int_1^\infty x^{-s}\,\mathrm dx$ 比较，可以显式分出这个发散项。余下的差值由点数函数 $\lfloor x\rfloor$ 与连续长度 $x$ 之间的小数部来描述。这个余项的积分收敛得更远，从而能为原级数定义域外的函数值提供依据。

## 2.1 部分求和把整数点数引入积分

**引理 2.1（有限部分求和）。** 设 $N\ge1$ 为整数，记
$$
A(x)=\sum_{1\le n\le x}a(n)\qquad(x\ge1).
$$
若 $f:[1,N]\to\mathbb C$ 连续可微，则
$$
\sum_{n=1}^N a(n)f(n)
=A(N)f(N)-\int_1^N A(x)f'(x)\,\mathrm dx.
\tag{2.1}
$$

**证明。** 在积分中将阶梯函数 $A$ 写成有限和，每项 $a(n)$ 仅在 $x\ge n$ 时计入，故
$$
\int_1^N A(x)f'(x)\,\mathrm dx
=\sum_{n=1}^N a(n)\int_n^N f'(x)\,\mathrm dx
=A(N)f(N)-\sum_{n=1}^N a(n)f(n).
$$
$n=N$ 的积分为空区间，值为零，公式也适用于 $N=1$。

取 $a(n)=1$、$f(x)=x^{-s}$，于是 $A(x)=\lfloor x\rfloor$。与第一章相同，$x^{-s}$ 用实对数定义。写 $\{x\}=x-\lfloor x\rfloor$。由 (2.1) 得
$$
\begin{aligned}
\sum_{n=1}^N n^{-s}
&=N^{1-s}+s\int_1^N\lfloor x\rfloor x^{-s-1}\,\mathrm dx\\
&=N^{1-s}+s\int_1^N x^{-s}\,\mathrm dx
    -s\int_1^N\{x\}x^{-s-1}\,\mathrm dx .
\end{aligned}
\tag{2.2}
$$
当 $\operatorname{Re}s>1$ 时，边界项 $N^{1-s}$ 趋于零，两个积分都绝对收敛，其中 $\int_1^\infty x^{-s}\,\mathrm dx=1/(s-1)$。因此在级数原来的定义域上，
$$
\zeta(s)=\frac{s}{s-1}-sI(s),\qquad
I(s)=\int_1^\infty\{x\}x^{-s-1}\,\mathrm dx .
\tag{2.3}
$$
把整数点数换成 $x$ 以后分出了显式的分式。余积分只含大小不到 $1$ 的小数部。

## 2.2 小数部积分在更大的半平面上全纯

**定理 2.2（积分与延拓）。** 积分 $I(s)$ 在 $\operatorname{Re}s>0$ 绝对收敛并定义全纯函数。式 (2.3) 的右端给出 $\zeta$ 在这个半平面上的亚纯延拓，唯一的极点在 $s=1$，是留数为 $1$ 的简单极点。

**证明。** 写 $\sigma=\operatorname{Re}s>0$。由 $0\le\{x\}<1$ 可得尾积分界
$$
\left|\int_N^\infty\{x\}x^{-s-1}\,\mathrm dx\right|
\le\int_N^\infty x^{-\sigma-1}\,\mathrm dx
=\frac{N^{-\sigma}}{\sigma}\qquad(N\ge1).
\tag{2.4}
$$
故积分绝对收敛，并且在每个 $\sigma\ge\delta>0$ 的闭半平面上，截断积分都一致收敛，尾界为 $N^{-\delta}/\delta$。

为核对全纯性，固定 $s$，取非零复增量 $h$ 且 $|h|<\sigma/2$。在积分的差商中用
$$
\frac{x^{-s-h-1}-x^{-s-1}}{h}
=-(\log x)\int_0^1 x^{-s-u h-1}\,\mathrm du.
$$
这是把 $u\mapsto x^{-s-u h-1}$ 在 $[0,1]$ 上求导后积分得到的。右侧绝对值至多为 $(\log x)x^{-1-\sigma/2}$，在 $[1,\infty)$ 上可积。乘上 $\{x\}$ 后仍由同一函数控制。由支配收敛，可让 $h\to0$ 进入积分并得到
$$
I'(s)=-\int_1^\infty\{x\}(\log x)x^{-s-1}\,\mathrm dx .
\tag{2.5}
$$
这证明 $I$ 在 $\sigma>0$ 上复可微，因而全纯。

式 (2.3) 已在 $\sigma>1$ 上与原级数相同，故右边是所求延拓。将分式写成
$$
\frac{s}{s-1}=\frac1{s-1}+1
$$
可见 $\zeta(s)-1/(s-1)=1-sI(s)$ 在 $\sigma>0$ 全纯。于是 $s=1$ 为简单极点，留数 $1$，它是这个半平面内唯一的极点。

## 2.3 一个有限和、一个校正项和可控的余项

对 $\operatorname{Re}s>0$、$s\ne1$，将 (2.2) 中的有限积分算出，再从 (2.3) 的无穷积分里分出 $[1,N]$ 一段，得到
$$
\zeta(s)=
\sum_{n=1}^N n^{-s}+\frac{N^{1-s}}{s-1}
-s\int_N^\infty\{x\}x^{-s-1}\,\mathrm dx .
\tag{2.6}
$$
具体地，(2.2) 中前两项合并为 $s/(s-1)-N^{1-s}/(s-1)$，故把 $N^{1-s}/(s-1)$ 补回去，再减去剩余的尾积分即可。式 (2.4) 给出最后一项的绝对值上界 $|s|N^{-\sigma}/\sigma$。这一截断表达式见 [NIST DLMF，§25.2，式 (25.2.8)](https://dlmf.nist.gov/25.2.E8)。

**例 2.1。** 在实点 $s=1/2$，原来的级数 $\sum n^{-1/2}$ 发散。式 (2.3) 却给出延拓值
$$
\zeta(1/2)=-1-\frac12\int_1^\infty\{x\}x^{-3/2}\,\mathrm dx.
$$
小数部在每个两个相邻整数之间都严格介于 $0$ 与 $1$，故这个积分严格介于 $0$ 与 $\int_1^\infty x^{-3/2}\,\mathrm dx=2$ 之间。于是 $-2<\zeta(1/2)<-1$。

**例 2.2。** 设 $H_N=\sum_{n=1}^N1/n$。在 (2.2) 中取 $s=1$，得到
$$
H_N-\log N=1-\int_1^N\{x\}x^{-2}\,\mathrm dx.
$$
因此 $H_N-\log N$ 有极限 $\gamma=1-I(1)$，称为 Euler 常数。由 (2.4)，$0\le H_N-\log N-\gamma\le 1/N$。去掉 $\zeta$ 在 $s=1$ 的主部后，余下全纯函数 $1-sI(s)$ 在 $1$ 处的值正是 $\gamma$。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**2.1。** 在 (2.6) 中取 $s=2$、$N=2$，计算有限和与校正项之和，并根据尾积分证明 $3/2<\zeta(2)<7/4$。

</div>

<div data-mb-exercise="ch02-ex02">

**2.2。** 在 (2.6) 中取 $s=1/2$、$N=4$，写出包含有限和、校正项的精确表达式，并用尾积分的符号和上界给出 $\zeta(1/2)$ 的一个长度为 $1/2$ 的区间。

</div>

<div data-mb-exercise="ch02-ex03">

**2.3。** 用例 2.2 在 $N=4$ 时给出 $\gamma$ 的上下界，使两界相差 $1/4$。

</div>

<div data-mb-exercise="ch02-ex04">

**2.4。** 令 $G(s)=\zeta(s)-1/(s-1)$，在 $s=1$ 取其全纯延拓值。用 (2.5) 把 $G'(1)$ 写成一个绝对收敛的积分，并证明 $|G'(1)|\le2$。

</div>

<div data-mb-exercise="ch02-ex05">

**2.5。** 令 $a(n)=(-1)^{n-1}$。用部分求和及 $A(x)$ 的界证明 $\sum_{n\ge1}a(n)n^{-s}$ 在 $\operatorname{Re}s>0$ 收敛且局部一致。在实数 $s>1$ 时分离奇偶项，再令 $s\downarrow1$，利用 $\zeta$ 的留数求交错调和级数的和。

</div>
