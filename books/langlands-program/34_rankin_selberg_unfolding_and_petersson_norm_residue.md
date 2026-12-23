# 第三十四章　Rankin–Selberg 展开与 Petersson 范数的留数

上一章的展开可以用一个指数项挑出一项 Fourier 系数。现在把两个尖点形式相乘后沿横向取平均，能够一次把所有同序号的系数配好；还缺一个在竖直方向加权、而且能在基本域上合法积分的整体函数。这里用非全纯 Eisenstein 级数提供这个权重。先在绝对收敛区内得到 Dirichlet 级数，然后不用完整的 Fourier–Bessel 展开，只靠按互素条件整理后的 Riemann 和控制余项，便能到达 $s=1$ 并从留数恢复 Petersson 内积。

## 34.1　同序号系数的加权和从哪里来

沿用[上一章](33_poincare_series_and_petersson_coefficient_functionals.md)的群与参数，对 $\operatorname{Re}s>1$ 定义
$$
E(z,s)=\sum_{\gamma\in\Gamma_\infty\backslash\Gamma}
        (\operatorname{Im}\gamma z)^s.
$$
正实数的复幂始终取实对数。写 $\operatorname{Im}\gamma z=y/|cz+d|^2$，再用上一章分母估计把 $k$ 换成 $2\operatorname{Re}s$，可得在 $z,s$ 的紧子集上绝对一致收敛。这个级数在 $z$ 方向权为零并对 $\Gamma$ 不变；它不是全纯的高权 Eisenstein 级数。

对同偶权 $k>2$ 的两个尖点形式 $f,g$，写
$$
D_{f,g}(s)=\sum_{n\ge1}
 \frac{a_n(f)\overline{a_n(g)}}{n^{s+k-1}},
 \qquad \operatorname{Re}s>1.
$$

**命题 34.1（经典展开）。** 在上述半平面有
$$
\int_{\Gamma\backslash\mathbb H} E(z,s) f(z)\overline{g(z)}\,y^k\,d\mu
=\frac{\Gamma(s+k-1)}{(4\pi)^{s+k-1}}D_{f,g}(s).
$$

**证明。** $f(z)\overline{g(z)}y^k$ 与 $d\mu$ 均不变。把每项的积分按陪集展开，得到 $0\le x<1,\ y>0$ 上的 $f(x+iy)\overline{g(x+iy)}y^{s+k-2}\,dx\,dy$。绝对值在 $0<y\le1$ 可用 $y^{\operatorname{Re}s-2}$ 的常数倍控制，因为 $y^{k/2}|f|,y^{k/2}|g|$ 全局有界。$y\ge1$ 由两个尖点形式的指数衰减控制，所以绝对可积。先在 $x$ 方向积分取 Fourier 正交，得到 $\sum_n a_n(f)\overline{a_n(g)} e^{-4\pi n y}$。若 $f=g$，对实 $s>1$，与 $y^{s+k-2}$ 相乘可用非负项求和与积分互换，故系数平方的 Mellin 级数收敛；一般 $f,g$ 由 Cauchy–Schwarz 对权 $n^{-\operatorname{Re}s-k+1}$ 的两列作估计，得到绝对收敛并可逐项积分。最后每项以 $t=4\pi n y$ 代换，得到公式。$\square$

## 34.2　只用 Riemann 和延拓到极点附近

**引理 34.2（常数项与可控余项）。** 在 $\operatorname{Re}s>1$，
$$
E(x+iy,s)=y^s+\phi(s)y^{1-s}+R(x,y;s),\qquad
\phi(s)=\sqrt{\pi}\,
   \frac{\Gamma(s-1/2)}{\Gamma(s)}
   \frac{\zeta(2s-1)}{\zeta(2s)}.
$$
$R$ 的横向平均为零，并对每个 $z$ 在 $\operatorname{Re}s>1/2$ 全纯。在这一半平面的任意参数紧集上，若 $\sigma=\operatorname{Re}s$，则 $|R(x,y;s)|\le C y^{-\sigma}$，常数与 $x,y$ 无关。

**证明。** 对固定 $y>0$，设 $h_{y,s}(u)=(u^2+y^2)^{-s}$。对网格步长 $\ell/c$，将每个网格点的读数与其右侧一个网格区间上的均值比较。由微积分基本定理，每段误差至多为 $\int_{\text{该段}}|h'_{y,s}|$。求和得到
$$
\left|\sum_{n\in\mathbb Z}h_{y,s}(x+\ell n/c)
  -\frac c\ell\,J(y,s)\right|
\le\int_{\mathbb R}|h'_{y,s}(u)|\,du
=\frac{2|s|}{\sigma}y^{-2\sigma},
$$
其中 $J(y,s)=\int_{\mathbb R}h_{y,s}(u)\,du=\sqrt\pi\,\Gamma(s-1/2)y^{1-2s}/\Gamma(s)$，后式由缩放及 Beta 积分得到。这些式子对 $\sigma>1/2$ 成立；等式和估计只涉及容易绝对收敛的单一网格与积分。

在 $c\ge1$ 的陪集上，按本原下排求和；第 $c$ 行为 $y^s c^{-2s}\sum_{(c,d)=1}h_{y,s}(x+d/c)$。展开互素指示函数 $\mathbf1_{\{(c,d)=1\}}=\sum_{\ell\mid(c,d)}\mu(\ell)$，其中 $\mu$ 是 Möbius 函数。把每个子网格用上式替换，主项系数恰为 $\sum_{\ell\mid c}\mu(\ell)c/\ell=\varphi(c)$，即 $c$ 的欧拉函数。再由绝对收敛时的除数求和，
$$
\sum_{c\ge1}\frac{\varphi(c)}{c^{2s}}
=\left(\sum_{\ell\ge1}\frac{\mu(\ell)}{\ell^{2s}}\right)
 \left(\sum_{r\ge1}r^{1-2s}\right)
=\frac{\zeta(2s-1)}{\zeta(2s)}.
$$
乘回 $y^sJ(y,s)$，得到所给的常数项。每个子网格在 $x\in[0,1]$ 的均值正是 $(c/\ell)J$（因为一包含整数个网格周期），所以所有误差横向均值为零。

关键是在估计误差时，每行只损失除数个数 $\tau(c)$，没有损失比例于 $c$ 的因子。乘回 $y^s c^{-2s}$，误差总界为 $C y^{-\sigma}\sum_{c\ge1}\tau(c)c^{-2\sigma}$。当 $\sigma>1/2$，这项是绝对收敛的，因为该和等于 $\zeta(2\sigma)^2$。每一个子网格误差在这半平面全纯，且上述界在参数紧集上一致，所以它们的和 $R$ 在这里全纯。$\square$

## 34.3　提取 s 等于一的留数

**定理 34.3（级别一的范数留数）。** $D_{f,g}(s)$ 在 $s=1$ 附近亚纯，至多有一阶极点，且
$$
\operatorname*{Res}_{s=1}D_{f,g}(s)
=\frac{3(4\pi)^k}{\pi\,\Gamma(k)}\langle f,g\rangle .
$$

**证明。** 在 $s=1$ 附近，$\zeta(2s)\ne0$，只需用 $\zeta(2)>0$ 和连续性。这里 $\zeta(2s-1)$ 的简单极点可从
$$
\zeta(w)-\frac1{w-1}
=\sum_{n\ge1}\left(n^{-w}-\int_n^{n+1} t^{-w}\,dt\right)
$$
看出：右侧在 $\operatorname{Re}w>0$ 局部一致收敛，因为每项可用 $|w|\,n^{-\operatorname{Re}w-1}$ 控制；左侧先在 $\operatorname{Re}w>1$ 成立。因此 $\zeta(2s-1)$ 在 $s=1$ 留数为 $1/2$。$\Gamma(1/2)=\sqrt\pi$、$\Gamma(1)=1$，再用 Basel 和 $\zeta(2)=\pi^2/6$，得到 $\phi$ 的留数为 $\pi/(2\zeta(2))=3/\pi$。引理中的 $R$ 全纯，而 $y^{1-s}$ 在 $s=1$ 取一，故 $E(z,s)$ 的留数是同一个常数 $3/\pi$，与 $z$ 无关。

在 $\Gamma$ 的标准基本域，$y\ge\sqrt3/2$，$x$ 有界，而 $f\bar g$ 在无穷尖点指数衰减。由引理 34.2 的界，去掉极点后需要积分的 $s$ 参数族在邻域中可统一用一个关于 $y$ 的多项式增长界乘这个指数衰减控制。因此乘 $(s-1)$ 后的基本域积分在邻域中全纯，且可在 $s=1$ 代入，所得就是 $(3/\pi)\langle f,g\rangle$。在命题 34.1 的右侧，乘在 $D_{f,g}$ 外的因子在该点全纯非零，值为 $\Gamma(k)/(4\pi)^k$。除回去即得所求留数。$\square$

特别对 $f=g\ne0$，留数严格为正，并与尖点形式的能量成比例。只证明了 $s=1$ 附近的延拓，不声称已有全平面函数方程，也不由这份积分逐项推出 Fourier 系数的最佳界。经典背景可参见 [Garrett, *Basic Rankin–Selberg*](https://www-users.cse.umn.edu/~garrett/m/v/basic_rankin_selberg.pdf)。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 从 $\varphi(p^e)=p^e-p^{e-1}$（$e\ge1$）及 $\varphi(1)=1$ 出发，计算 $\sum_{e\ge0}\varphi(p^e)p^{-2es}$ 的局部和，并在 $\operatorname{Re}s>1$ 复核引理 34.2 中的 $\zeta$ 比值。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 对任意绝对可积、绝对连续且导数绝对可积的实或复函数 $h$，补证引理所用的统一网格误差界，说明它为何不随网格步长放大。再用 $c=12$ 的除数计算主项系数。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 对任何 $f,g\in S_k$，直接用各自的平方系数 Dirichlet 级数证明 $D_{f,g}$ 在 $\operatorname{Re}s>1$ 绝对收敛。证明若二者 Petersson 正交，则混合级数在 $s=1$ 全纯。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 对 $f\ne0$，把 Fourier 系数正规化为 $b_n=a_n(f)n^{-(k-1)/2}$。写出 $\sum |b_n|^2n^{-s}$ 的留数，并反解 $\|f\|^2$；核对不能把 Gamma 因子写成 $\Gamma(k-1)$。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 令 $c_n=1+n^{3/4}\mathbf1_{\{n=2^j,\ j\ge1\}}$。证明其 Dirichlet 级数在 $s=1$ 也只有一个留数为一的简单极点，但系数不有界。说明这为什么提醒我们不要把某个平方系数级数的留数直接读成逐点估计。

</div>

[查看本章习题解答](SOLUTIONS.md#第三十四章)
