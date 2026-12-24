# 第七十五章　Bloch 空间的双曲尺度、小 Bloch 闭包与不可分性

第 33 章从 Bergman 投影的端点引出了 Bloch 半范数，上一章又从稠密漏值的几何限制导出了相同的量。它的自然性来自单位圆盘的双曲长度元：靠近圆周时，普通欧氏距离虽然很小，却可能对应很长的双曲距离。Bloch 半范数正好测量全纯函数在这个内在尺度上的 Lipschitz 常数。本章证明这一等价关系，并研究边界斜率趋零的小 Bloch 空间；最后用稀疏幂级数构造不可数个彼此分离的函数，说明整个 Bloch 空间与它的可分闭子空间有本质差别。

## 75.1 半范数与双曲距离

定义
$$
 b(f)=\sup_{z\in\mathbb D}(1-|z|^2)|f'(z)|,
 \qquad \|f\|_{\mathcal B}=|f(0)|+b(f).
$$
Bloch 空间 $\mathcal B$ 为此范数有限的全纯函数。

**引理 75.1（完备性）**　$\mathcal B$ 是 Banach 空间。

**证明。** 若 $(f_n)$ 为此范数下 Cauchy 序列，则 $f_n(0)$ 为 Cauchy，且导数在每个紧子圆盘上一致 Cauchy（因为 $1-|z|^2$ 下界为正）。因此 $f_n'$ 局部一致收敛到某全纯函数 $g$。圆盘单连通，取 $g$ 的原函数并用 $\lim f_n(0)$ 归一化，记为 $f$，得到 $f_n\to f$ 局部一致。对任意固定 $z$，$(1-|z|^2)|f_n'(z)-f'(z)|$ 是 $m\to\infty$ 时相同量中 $f'$ 换成 $f_m'$ 的极限。因此由 Cauchy 条件，可以对充分大的 $n$ 在所有 $z$ 上得到同一任意小上界，说明 $b(f_n-f)\to0$；原点值也收敛。故 $f\in\mathcal B$ 且范数收敛。证毕。

在单位圆盘定义长度元
$$
 ds_{\mathrm{hyp}}=\frac{|dz|}{1-|z|^2},
$$
采用不带额外因子二的归一化。对于 $z,w\in\mathbb D$，令路径距离 $d_{\mathrm{hyp}}(z,w)$ 为所有连接它们的分段光滑曲线的此种长度下确界。记圆盘自同构 $\phi_z(w)=(w-z)/(1-\bar z w)$。

**命题 75.2（路径距离的公式）**
$$
 d_{\mathrm{hyp}}(z,w)=\operatorname{arctanh}|\phi_z(w)|,
 \qquad
 \operatorname{arctanh}r=\frac12\log\frac{1+r}{1-r}.
$$

**证明。** 圆盘自同构满足
$$
 \frac{|\phi'_z(u)|}{1-|\phi_z(u)|^2}
 =\frac{1}{1-|u|^2};
$$
直接代入分式即可验证。这说明自同构保持上述长度，因此只需计算原点到 $a=\phi_z(w)$ 的距离。沿半径走，长度为 $\int_0^{|a|}(1-t^2)^{-1}dt=\operatorname{arctanh}|a|$。对于任意连接路径 $\gamma$，其模长函数 $r(t)=|\gamma(t)|$ 绝对连续，且 $|r'(t)|\le|\gamma'(t)|$ 几乎处处。因此路径长度至少为
$$
 \int\frac{|r'(t)|}{1-r(t)^2}\,dt
 \ge\left|\int\frac{r'(t)}{1-r(t)^2}\,dt\right|
 =\operatorname{arctanh}|a|.
$$
径向路径取得下界，得结论。证毕。

**定理 75.3（Bloch 半范数的内在 Lipschitz 刻画）**　对任意全纯函数 $f$，
$$
 b(f)=\sup_{z\ne w}
 \frac{|f(z)-f(w)|}{d_{\mathrm{hyp}}(z,w)},
$$
允许两边为无穷。且对任意圆盘自同构 $\varphi$ 有 $b(f\circ\varphi)=b(f)$。

**证明。** 若 $b(f)<\infty$，沿任意路径积分得到
$$
 |f(z)-f(w)|\le b(f)\int_\gamma\frac{|du|}{1-|u|^2}.
$$
取路径长度下确界得比值不超过 $b(f)$；若 $b(f)=+\infty$，这个方向的广义实数不等式也成立。反向，固定 $z$ 并令 $w\to z$。由 $\phi_z(w)=(w-z)/(1-\bar z w)$ 和 $\operatorname{arctanh}r/r\to1$，
$$
 d_{\mathrm{hyp}}(z,w)=\frac{|w-z|}{1-|z|^2}+o(|w-z|),
$$
而 $|f(w)-f(z)|/|w-z|\to|f'(z)|$；故比值的极限为 $(1-|z|^2)|f'(z)|$。取 $z$ 上确界得反向不等式。最后自同构是路径距离等距映射且满射，所以相异点比值的上确界在复合后保持不变。证毕。

## 75.2 小 Bloch 空间与多项式闭包

定义小 Bloch 空间
$$
 \mathcal B_0=\{f\in\mathcal B:
       (1-|z|^2)|f'(z)|\to0\text{ 当 }|z|\uparrow1\}.
$$
这是一个统一的边界趋零条件，而非对某几条半径单独取极限。

**定理 75.4（多项式闭包）**　$\mathcal B_0$ 恰为复系数多项式在 Bloch 范数下的闭包。特别地，它是闭的可分子空间。

**证明。** 多项式的导数在闭圆盘有界，故都属于 $\mathcal B_0$。若 $f_n\in\mathcal B_0$ 且 $\|f_n-f\|_{\mathcal B}\to0$，先取充分大的 $n$ 使 $b(f-f_n)$ 很小，再利用该 $f_n$ 的边界趋零；三角不等式说明 $f$ 仍在 $\mathcal B_0$。所以多项式闭包包含于小 Bloch 空间。

反向取 $f\in\mathcal B_0$，令 $f_r(z)=f(rz)$，$0<r<1$。我们证明 $f_r\to f$ 于 Bloch 范数。任给 $\varepsilon>0$，存在 $R_0<1$，使得当 $|u|>R_0$ 时 $(1-|u|^2)|f'(u)|<\varepsilon$。取 $R_0<R<1$，并令 $r$ 充分接近一使 $rR>R_0$。若 $|z|>R$，便有
$$
 \begin{aligned}
 (1-|z|^2)|f_r'(z)|
 &=\frac{r(1-|z|^2)}{1-r^2|z|^2}
   (1-|rz|^2)|f'(rz)|\\
 &\le\varepsilon ,
 \end{aligned}
$$
其中比值不超过一。同时 $(1-|z|^2)|f'(z)|<\varepsilon$，故两者之差的加权导数不超过 $2\varepsilon$。在紧子圆盘 $|z|\le R$ 上，由全纯导数连续性，$r f'(rz)$ 一致趋于 $f'(z)$。又 $f_r(0)=f(0)$。于是得 $f_r\to f$ 于 Bloch 范数。

每个固定的 $f_r$ 实际全纯于半径 $1/r>1$ 的圆盘，因此其 Taylor 多项式及其导数在闭单位圆盘一致收敛。Bloch 加权不超过一，故这些多项式于 Bloch 范数逼近 $f_r$，再用 $f_r\to f$，得所有小 Bloch 函数均位于多项式闭包。最后将每个系数逼近为实部虚部均有理的复数，有限次多项式的 Bloch 范数误差随系数趋零。所有这类多项式组成可数稠密集，所以 $\mathcal B_0$ 可分。证毕。

## 75.3 稀疏幂级数使整个空间不可分

对每个二进序列 $\epsilon=(\epsilon_k)_{k\ge1}$，其中 $\epsilon_k\in\{0,1\}$，定义稀疏幂级数
$$
 f_\epsilon(z)=\sum_{k=1}^\infty\epsilon_k z^{2^k}.
$$
在每个 $|z|\le r<1$ 的紧圆盘上一致绝对收敛，因为 $\sum r^{2^k}$ 收敛；所有这些函数都全纯且原点值为零。

**命题 75.5（稀疏函数族的统一范数上界）**　存在绝对常数 $C$，使所有上述 $f_\epsilon$ 满足 $b(f_\epsilon)\le C$。

**证明。** 对 $|z|=r$，
$$
 (1-r^2)|f_\epsilon'(z)|
 \le(1-r^2)\sum_{k\ge1}2^k r^{2^k-1}.
$$
若 $r\le1/2$，右侧受收敛常数级数 $\sum_{k\ge1}2^k(1/2)^{2^k-1}$ 控制。若 $r>1/2$，令 $\delta=1-r$，取整数 $K$ 使 $2^K\le1/\delta<2^{K+1}$。有限的前段 $k\le K$ 由
$$
 (1-r^2)\sum_{k\le K}2^k r^{2^k-1}
 \le2\delta\cdot 2^{K+1}\le4
$$
控制。对尾段，因 $r^{2^k-1}\le2e^{-\delta 2^k}$ 且 $\delta 2^K\in(1/2,1]$，以 $k=K+j$ 记，
$$
 (1-r^2)\sum_{j\ge1}2^{K+j}r^{2^{K+j}-1}
 \le4\sum_{j\ge1}2^j e^{-2^{j-1}},
$$
该级数收敛且与 $r$ 和 $\epsilon$ 无关。合并得到统一界。证毕。

**定理 75.6（Bloch 空间不可分）**　$\mathcal B$ 不可分，而小 Bloch 空间是它的真闭可分子空间。

**证明。** 设 $f(z)=\sum_{n\ge0}a_nz^n$ 是 Bloch 函数。由 Cauchy 对 $f'$ 的系数估计，对任意 $0<r<1$ 有
$$
 n|a_n|r^{n-1}\le\max_{|z|=r}|f'(z)|
 \le\frac{b(f)}{1-r^2}.
$$
取 $n\ge2$，$r=1-1/n$。则 $n(1-r^2)=2-1/n\ge1$；且
$$
 (1-1/n)^{n-1}\ge e^{-1},
$$
因为 $\log(1-1/n)=-\log(1+1/(n-1))\ge-1/(n-1)$。故 $b(f)\ge e^{-1}|a_n|$。

任意两个不同二进序列 $\epsilon,\eta$ 在某个指标 $k$ 取值不同，所以 $f_\epsilon-f_\eta$ 的第 $2^k$ 个系数绝对值为一。由上述界得
$$
 \|f_\epsilon-f_\eta\|_{\mathcal B}\ge e^{-1}.
$$
命题 75.5 保证所有这些函数确实属于同一个有界 Bloch 范数球。二进序列空间不可数，而半径小于 $e^{-1}/2$ 的球最多包含其中一个元素；若 $\mathcal B$ 存在可数稠密集，用它的等半径球覆盖空间就会与不可数性矛盾。故 $\mathcal B$ 不可分。结合定理 75.4，$\mathcal B_0$ 是可分闭子空间，必为真子空间。证毕。

注意这不仅仅是说 Bloch 函数很多：这里展示的是在同一个有界范数球中存在一族统一正距离分离的、不可能用可数个点稠密覆盖的函数。

## 习题

<div data-mb-exercise="ch75-ex01">

**75.1** 对整数 $n\ge1$ 求 $f(z)=z^n$ 的 Bloch 半范数。对 $n\ge2$ 求达到最大值的半径，并计算 $n\to\infty$ 的极限。

</div>

<div data-mb-exercise="ch75-ex02">

**75.2** 证明 $f(z)=\log((1+z)/(1-z))$ 属于 Bloch 空间但不属于小 Bloch 空间。

</div>

<div data-mb-exercise="ch75-ex03">

**75.3** 设 $f(z)=z$、$\varphi_a(z)=(a+z)/(1+\bar a z)$，求 $f\circ\varphi_a$ 的半范数和完整 Bloch 范数。说明完整范数为何不具有与半范数相同的不变性。

</div>

<div data-mb-exercise="ch75-ex04">

**75.4** 设 $f(z)=\sum_{n\ge0}a_nz^n$ 是 Bloch 函数，证明对 $n\ge2$ 有 $|a_n|\le e\,b(f)$，并求 $a_1$ 的简单上界。

</div>

<div data-mb-exercise="ch75-ex05">

**75.5** 若度量空间中存在不可数集合，且不同元素距离均至少为某个 $c>0$，证明该空间不可分。再说明这一结论如何应用于命题 75.5 的稀疏函数族。

</div>

[本章习题解答](SOLUTIONS.md#第七十五章)
