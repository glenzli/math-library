# 第一百三十三章 Kolmogorov–Riesz 紧致性：平移模、空间尾与有限秩投影

在有限维空间中有界集合自动相对紧，但在 $L^p(\mathbb R^d)$ 这样的无限维空间中，范数有界的函数可以不断向无穷远平移，也可以在越来越细的尺度上振荡。Kolmogorov–Riesz 紧致性判据将这两种非紧性现象分别量化为空间尾和一致平移连续性。本章证明其充要条件，并构造显式有限秩分片平均算子。有限秩近似的误差可由上述两个量作定量估计。

## 133.1 单个 Lᵖ 函数的两个消失量

设 $1\le p<\infty$，空间为 $L^p(\mathbb R^d)$，$\tau_h f(x)=f(x+h)$。对每个固定 $f$，
$$
\|1_{\{|x|_\infty>R\}}f\|_p\to0\quad(R\to\infty),\qquad
\|\tau_hf-f\|_p\to0\quad(h\to0).
$$
第一个极限由 $|f|^p\in L^1$ 的积分尾收敛性得到。第二个极限先对光滑紧支撑函数验证：函数一致连续，$h$ 充分小时非零区域保持在一个固定紧集，因此 $L^p$ 差的范数趋于零。再利用光滑紧支撑函数在 $L^p$ 中的稠密性和平移等距性推广至一般情形：取近似函数 $g$，
$$
\|\tau_h f-f\|_p\le2\|f-g\|_p+\|\tau_h g-g\|_p,
$$
先固定 $g$，再令 $h\to0$。上述稠密性仅对有限 $p$ 成立；$L^\infty$ 不具有一般的范数平移连续性，例如阶跃函数的任意非零平移均产生一致范数为一的差。

对函数族 $\mathcal F$，需考察这两个极限是否关于函数族一致成立。定义
$$
B=\sup_{f\in\mathcal F}\|f\|_p,\quad
A(R)=\sup_{f\in\mathcal F}\|1_{\{|x|_\infty>R\}}f\|_p,\quad
\omega(\delta)=\sup_{\substack{f\in\mathcal F\\|h|_\infty\le\delta}}\|\tau_hf-f\|_p.
$$

## 133.2 紧集的必要条件

**命题。** 若 $\mathcal F$ 在 $L^p$ 中相对紧，则 $B<\infty$、$A(R)\to0$、$\omega(\delta)\to0$。

证明：相对紧集合有界且全有界。任取 $\epsilon>0$，存在有限个中心 $g_1,\dots,g_m$ 使每个 $f\in\mathcal F$ 与某个网点的距离小于 $\epsilon$。截断是压缩映射，故
$$
\|1_{\{|x|_\infty>R\}}f\|_p\le\epsilon+\max_i\|1_{\{|x|_\infty>R\}}g_i\|_p.
$$
各网点的积分尾均趋于零，由网点的有限性可取充分大的 $R$，得 $A(R)\le2\epsilon$。同样平移等距性给
$$
\|\tau_hf-f\|_p\le2\epsilon+\max_i\|\tau_h g_i-g_i\|_p.
$$
由有限个中心的平移连续性，当 $\delta$ 充分小时， $\omega(\delta)\le3\epsilon$。令 $\epsilon\downarrow0$ 即证。

有限网与截断、平移算子的一致范数控制保证了点态极限在相对紧集上的一致性。

## 133.3 分片平均的定量误差

取边长为 $\ell>0$ 的半开立方体网格 $Q_k=\ell(k+[0,1)^d)$，$k\in\mathbb Z^d$。定义分片平均
$$
P_\ell f=\sum_k \left(\frac1{|Q_k|}\int_{Q_k} f(y)\,dy\right)1_{Q_k}.
$$
因 $p\ge1$，$f$ 在有限测度立方体上可积，由 Jensen 不等式，
$$
\|P_\ell f\|_p^p\le\sum_k\int_{Q_k}|f|^p=\|f\|_p^p.
$$
故该算子是范数不超过一、值域为无限维的线性投影。同时，在每个立方体上
$$
\left|f(x)-\frac1{|Q_k|}\int_{Q_k}f(y)dy\right|^p
\le \ell^{-d}\int_{Q_k}|f(x)-f(y)|^pdy.
$$
对 $x$ 积分并就各网格单元求和，令 $h=y-x$。若 $x,y$ 位于同一立方体中，必有 $|h|_\infty\le\ell$；去除这一限制后积分不减。由 Tonelli 定理得
$$
\begin{aligned}
\|f-P_\ell f\|_p^p
&\le \ell^{-d}\int_{[-\ell,\ell]^d}\int_{\mathbb R^d}|f(x)-f(x+h)|^p dx\,dh\\
&\le 2^d\sup_{|h|_\infty\le\ell}\|\tau_hf-f\|_p^p.
\end{aligned}
$$
对 $\mathcal F$ 取上确界，得到一致逼近误差界 $\sup_\mathcal F\|f-P_\ell f\|_p\le2^{d/p}\omega(\ell)$。

## 133.4 充分性与 Kolmogorov–Riesz 判据

**定理。** 对 $1\le p<\infty$，$\mathcal F\subset L^p(\mathbb R^d)$ 相对紧当且仅当
$$
B<\infty,\qquad A(R)\longrightarrow0,\qquad \omega(\delta)\longrightarrow0.
$$
必要性已证。以下证明充分性。取 $R>0$、$\ell>0$，选取所有与闭立方体 $[-R,R]^d$ 相交的网格立方体，记其并为 $E_{R,\ell}$；该集合由有限个立方体组成，且包含 $[-R,R]^d$（至多差边界零测集），并包含于 $[-R-\ell,R+\ell]^d$。定义有限秩线性算子
$$
P_{R,\ell}f=1_{E_{R,\ell}}P_\ell f.
$$
它的值域由这些有限个示性函数张成，范数不超过一。因为截断区域是网格单元的并，在其补集的各网格单元上应用 Jensen 不等式得
$$
\|P_\ell f-P_{R,\ell}f\|_p
=\|1_{E_{R,\ell}^c}P_\ell f\|_p
\le\|1_{E_{R,\ell}^c}f\|_p\le\|1_{\{|x|_\infty>R\}}f\|_p.
$$
于是对于整个函数族，
$$
\boxed{\sup_{f\in\mathcal F}\|f-P_{R,\ell}f\|_p
\le 2^{d/p}\omega(\ell)+A(R).}
$$
任取误差 $\epsilon>0$，先取充分大的 $R$ 控制积分尾，再取充分小的 $\ell$ 控制平移模，右边可不超过 $\epsilon/2$。投影像包含于有限维空间中的有界球（半径至多 $B$），故存在有限 $\epsilon/2$ 网。由三角不等式，原集合具有有限 $\epsilon$ 网，因而全有界；$L^p$ 的完备性保证其闭包紧。证毕。

## 133.5 导数控制及反例

若 $f\in C_c^1(\mathbb R^d)$，沿线段应用微积分基本定理， $f(x+h)-f(x)=\int_0^1 \nabla f(x+sh)\cdot h\,ds$，由 Minkowski 积分不等式与平移等距性得
$$
\|\tau_hf-f\|_p\le |h|_2\|\nabla f\|_p.
$$
这可由稠密逼近推广到 $C_c^\infty$ 在 $\|f\|_p+\|\nabla f\|_p$ 下的闭包。故如果 $\mathcal F$ 的函数和梯度 $L^p$ 范数有统一上界且支撑都在同一有界盒内，则三条件满足，得到 $L^p$ 相对紧。这是一种直接的紧致嵌入证明：不仅有紧致性，还能由网格尺度估计统一投影残差。

三个条件的作用可以分别从反例看出。若 $f_n$ 是一个非零紧支撑函数向远处平移，则范数有界、平移模一致消失，但空间尾不一致消失。若 $f_n(x)=1_{(0,1)}(x)e^{2\pi i n x}$（一维），则范数恒为一且空间尾统一消失；取 $h_n=1/(2n)$，在重叠区间 $(0,1-h_n)$ 上两函数相差相反相位，故平移差的 $L^p$ 范数至少 $2(1-h_n)^{1/p}$，一致平移连续性失败。若仅取 $\{n f:n\ge1\}$，范数有界性直接失败；因此不能把紧致性混同于单个函数的尾或平移性质。

## 习题

<div data-mb-exercise="ch133-ex01">

证明单个 $L^p$ 函数的平移范数连续性，并用有限网证明相对紧集合的空间尾和平移模的一致收敛性。

</div>
<div data-mb-exercise="ch133-ex02">

证明全网格分片平均算子的压缩性及平移误差估计，说明 $2^{d/p}$ 的来源。

</div>
<div data-mb-exercise="ch133-ex03">

构造有限秩截断分片平均算子，并证明 Kolmogorov–Riesz 判据的充分性。

</div>
<div data-mb-exercise="ch133-ex04">

证明梯度范数对平移误差的估计，从而推导具有共同有界支撑的一阶 Sobolev 有界集在 $L^p$ 中相对紧。

</div>
<div data-mb-exercise="ch133-ex05">

分别用平移的紧支撑函数、高频振荡函数说明空间尾与平移模的必要性，证明振荡反例中的平移差下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十三章)
