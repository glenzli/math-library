# 第三十九章　圆盘边界质量多一点、少一点，哪两种等频振型先分开

单位圆盘的第 $m$ 个正 Steklov 频率有两个振型，余弦和正弦。保持圆盘本身不变、仅改变边界的质量密度，这两个方向的频率就可能分开。不过并非任意小的密度振荡都会立即产生分裂，也可能需要通过其他频率的耦合在二阶才显现。我们将用 Fourier 模态逐项计算这一过程，并给出一种边界权虽然不均匀、整个谱却完全不变的几何例子。

## 39.1 边界 Fourier 方程与一个双重本征值的有限维归约

令 $\mathbb D$ 为单位圆盘，边界角坐标为 $\theta$，取归一测度 $d\theta/(2\pi)$。对于边界函数 $f=\sum_{n\in\mathbb Z} f_n e^{in\theta}$，其调和延拓为 $\sum f_n r^{|n|}e^{in\theta}$，Dirichlet–Neumann 算子为

$$
\Lambda e^{in\theta}=|n|e^{in\theta}.
$$

带正边界权 $\rho(\theta)$ 的 Steklov 问题为

$$
\Lambda f=\sigma\rho f,\qquad
\frac{\langle\Lambda f,f\rangle}{\langle\rho f,f\rangle}.
\tag{39.1}
$$

右式是 Rayleigh 商，常值零频率计入谱表；非零特征函数必对常值加权正交。能量型定义在 $H^{1/2}$，其 Fourier 能量是 $\sum |n||f_n|^2$；该空间嵌入 $L^2$ 紧，因此正权有一致上下界时上述广义谱具离散性，并服从极小极大原理。

取 $\rho=1+\varepsilon\cos(k\theta)$，$k\ge1$ 为整数、$|\varepsilon|<1$。令 $W$ 为乘 $\cos(k\theta)$ 的算子，于是

$$
W e^{in\theta}=\tfrac12(e^{i(n+k)\theta}+e^{i(n-k)\theta}).
\tag{39.2}
$$

当 $\varepsilon=0$，以 $m\ge1$ 为中心的本征空间 $E_m$ 由 $e^{im\theta},e^{-im\theta}$ 张成。设 $P$ 为其平直 $L^2$ 正交投影、$Q=I-P$，将本征向量拆为 $f=u+v$，$u=Pf,v=Qf$。对 $\sigma$ 在 $m$ 的小邻域内，$\Lambda-\sigma$ 在 $Q$ 空间可逆，逆范数有统一上界（其他整数频率与 $m$ 至少差一）；$\varepsilon$ 充分小时，由 Neumann 级数得到

$$
R(\sigma,\varepsilon)=
\left[Q(\Lambda-\sigma I-\sigma\varepsilon W)Q\right]^{-1}.
$$

因广义本征方程右侧属于 $L^2$，其本征函数确实在 $H^1$。此处逆只在 $Q$ 空间取，$\Lambda$ 取其 $L^2$ 自伴定义域 $H^1$。由 $Q$ 分量方程得 $v=\sigma\varepsilon R(\sigma,\varepsilon)QWPu$，代回 $P$ 分量：

$$
\left[(m-\sigma)I-\sigma\varepsilon PWP
-\sigma^2\varepsilon^2 PWQ R(\sigma,\varepsilon)QWP\right]u=0.
\tag{39.3}
$$

这是精确的两维方程，近 $m$ 的本征向量必有 $u\ne0$。由权的上下界和极小极大原理，原来 $m$ 处的两个本征值仍在该邻域，其他本征值不进入，故归约描述了这两支。反射 $\theta\mapsto-\theta$ 保持 $\Lambda,W$、投影及整个归约矩阵，交换两个基向量。因此矩阵在余弦和正弦的实方向分别是标量；在 $(\sigma,\varepsilon)=(m,0)$ 每个标量对于 $\sigma$ 的导数皆为负一。隐函数定理给出两支实解析频率，可逐阶计算，无需求出全部无穷 Fourier 系数。

## 39.2 一阶只有边界权的二倍频能造成分裂

由 (39.3) 取一阶，令 $\sigma=m+\varepsilon\mu+O(\varepsilon^2)$，则

$$
\mu u=-mPWPu.
$$

由 (39.2)，$PWP$ 的对角元皆为零；仅当 $k=2m$ 时，才能从 $+m$ 频率移至 $-m$，这时其非对角元均为 $1/2$。所以 $k=2m$ 的情形下，

$$
\sigma_{\cos}=m-\frac m2\varepsilon+O(\varepsilon^2),\qquad
\sigma_{\sin}=m+\frac m2\varepsilon+O(\varepsilon^2).
\tag{39.4}
$$

若 $k\ne2m$，一阶矩阵为零，两支一阶导数都为零。在角向质量较大的地方，振型若主要有较大的边界值，就可能用更小的频率满足相同能量。这在 $k=2m$ 的余弦方向上通过 (39.4) 直接体现，符号也可由 Rayleigh 商检查。

## 39.3 一阶看不出的变化如何经过中间频率在二阶显现

设 $k\ne2m$，写 $\sigma=m+\varepsilon^2\nu+O(\varepsilon^3)$。在 (39.3) 的二阶项中，逆可取 $\varepsilon=0,\sigma=m$ 的值，得到

$$
\nu u=-m^2PWQ(\Lambda-mI)^{-1}QWPu .
\tag{39.5}
$$

从 $+m$ 出发，$W$ 的第一步令频率变为 $m+k,m-k$；回到原频率要再以相反的步长移动。于是两个对角元相同，值为

$$
c_{m,k}=-\frac{m^2}{4}
\left(\frac1k+\frac1{|m-k|-m}\right)\qquad(k\ne2m).
\tag{39.6}
$$

两步能从 $+m$ 移至 $-m$，当且仅当 $k=m$；这时中间频率为零，逆的相应分母为 $-m$，所以 (39.5) 的非对角元为 $m/4$，而 (39.6) 恰为零。故在 $k=m$ 时

$$
\boxed{\sigma_{\cos}=m+\frac m4\varepsilon^2+O(\varepsilon^3),
\qquad
\sigma_{\sin}=m-\frac m4\varepsilon^2+O(\varepsilon^3).}
\tag{39.7}
$$

零频率在这里仍须作为中间分量保留；非零本征函数的条件是对加权常值正交，并不意味着它的平直 Fourier 常值分量恒零。如果 $k\ne m,2m$，两支在二阶都产生相同的位移 $c_{m,k}\varepsilon^2$。例如 $1\le k<m$ 时两个分母分别为 $k,-k$，位移为零；$m<k<2m$ 时位移为正；$k>2m$ 时位移为负。

还可得到一个超出有限阶展开的对称性结论。由于 (39.2) 只移动频率 $k$ 的倍数，按 $n\bmod k$ 划分的 Fourier 子空间严格不变。如果 $k$ 不整除 $2m$，则 $+m$ 与 $-m$ 属于不同子空间，而复共轭将两子空间的本征问题互相交换。所以近 $m$ 的两个本征值完全相同（充分小的 $|\varepsilon|$ 下），不只是到二阶为止。这一观察与 (39.4)、(39.7) 的共振条件相符；若 $k$ 整除 $2m$，只能说没有这种不同剩余类的保护，不能断言一定在某个指定阶分裂。

## 39.4 一种非均匀边界权可以让整个谱原样保留

取圆盘的 Möbius 自同构 $\phi_r(z)=(z-r)/(1-rz)$，实参数 $|r|<1$。边界弧长的伸缩密度为

$$
\rho_r(\theta)=|\phi_r'(e^{i\theta})|
=\frac{1-r^2}{1-2r\cos\theta+r^2}
=1+2\sum_{j\ge1}r^j\cos(j\theta).
\tag{39.8}
$$

对任意调和函数，复合 $\phi_r$ 还是调和函数；二维 Dirichlet 能量在共形变换下保持，边界的质量积分则按此伸缩密度变换。具体而言，若 $g$ 是原均匀权的边界测试，置 $f=g\circ\phi_r$，则

$$
\langle\Lambda f,f\rangle=\langle\Lambda g,g\rangle,
\qquad
\int_0^{2\pi}\rho_r(\theta)|f(\theta)|^2\,d\theta
=\int_0^{2\pi}|g(\vartheta)|^2\,d\vartheta.
$$

因为 $\phi_r$ 可逆，所有试验子空间也一一对应。由极小极大原理，权 $\rho_r$ 下的谱与均匀权谱完全相同。这是第 37 章[圆盘共形变换思想](37_disk_mobius_balance_and_weinstock_equality.md)的一种精确全谱实例。

它也检验了二阶分裂公式。对 $m=1$，$\rho_r=1+2r\cos\theta+2r^2\cos2\theta+O(r^3)$。若仅保留 $2r\cos\theta$，(39.7) 会给余弦方向增加 $r^2$、正弦方向减少 $r^2$；而 $2r^2\cos2\theta$ 的直接贡献由 (39.4) 分别为 $-r^2,+r^2$，恰好抵消。真正的几何变换中的高阶权项不可忽略，恰使两支乃至整个谱严格不变。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 对 $\rho=1+\varepsilon\cos4\theta$、$m=2$，写出余弦和正弦分支的一阶频率，并指出 $\varepsilon>0$ 时哪支较低。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对 $\rho=1+\varepsilon\cos3\theta$、$m=3$，计算两支的二阶位移，说明中间常值频率为何不能漏掉。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对 $m=2,k=3$ 与 $m=2,k=5$，分别计算 (39.6)，并说明频率的两支是否受到严格的不同 Fourier 剩余类保护。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 对 $m=3,k=2$，计算一阶及二阶项。此时两支能否从剩余类不变性直接断言完全等谱？说明原因。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 用 (39.8) 的几何论证说明权 $\rho_r$ 的第 $m$ 重双频率恰为 $m$，给出两个实本征函数的边界表达式；再核对 $m=1$ 的二阶抵消。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
